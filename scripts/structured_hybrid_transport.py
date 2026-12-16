#!/usr/bin/env python3
"""Fixed-role local transport; start the writer outside the client's OS boundary.

The operator chooses session, role, socket and capability file before launch.
The client only forwards JSON-RPC. Its request cannot select a host command,
session or role. Filesystem/socket isolation still needs native qualification.
"""
import argparse
import hmac
import io
import json
import os
from pathlib import Path
import secrets
import socket
import socketserver
import sys

from structured_pass import bridge

MAX_MESSAGE = 1024 * 1024


def line(stream):
    data = stream.readline(MAX_MESSAGE + 1)
    if not data or len(data) > MAX_MESSAGE or not data.endswith(b'\n'):
        raise ValueError('TRANSPORT_FRAME_INVALID')
    return data


def prepare(directory, session, role, socket_path):
    if role not in ('implementer', 'reviewer'):
        raise ValueError('TRANSPORT_ROLE_INVALID')
    root = Path(directory).resolve()
    root.mkdir(parents=True, mode=0o700, exist_ok=False)
    endpoint = {'schema':'hybrid-endpoint-v1', 'socket':str(Path(socket_path).absolute()),
                'capability':secrets.token_hex(32)}
    writer = {**endpoint, 'session':str(Path(session).resolve()), 'role':role}
    for name, value in (('client.json', endpoint), ('writer.json', writer)):
        path = root/name
        descriptor = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
        with os.fdopen(descriptor, 'w') as stream:
            json.dump(value, stream)
    return root/'client.json', root/'writer.json'


class Server(socketserver.UnixStreamServer):
    def __init__(self, config):
        from structured_pass.launcher import Corridor
        self.config = config
        if config['role'] not in ('implementer', 'reviewer') or config['schema'] != 'hybrid-endpoint-v1':
            raise ValueError('TRANSPORT_CONFIG_INVALID')
        path = Path(config['socket'])
        if path.exists() or path.is_symlink() or not path.is_absolute():
            raise ValueError('TRANSPORT_SOCKET_EXISTS')
        self.endpoint = path
        self.controller = Corridor(config['session'])
        if self.controller.config.get('interface') != 'hybrid-v1':
            raise ValueError('TRANSPORT_CONFIG_INVALID')
        super().__init__(str(path), Handler)
        os.chmod(path, 0o600)

    def server_close(self):
        super().server_close()
        self.endpoint.unlink(missing_ok=True)


class Handler(socketserver.StreamRequestHandler):
    def handle(self):
        self.request.settimeout(600)
        try:
            hello = json.loads(line(self.rfile))
            if set(hello) != {'capability'} or not isinstance(hello['capability'], str) or not hmac.compare_digest(
                    hello['capability'], self.server.config['capability']):
                raise ValueError('TRANSPORT_CAPABILITY_INVALID')
            request = line(self.rfile)
            result = io.StringIO()
            bridge.mcp(self.server.config['session'], self.server.config['role'], 'hybrid',
                       io.StringIO(request.decode()), result, instance=self.server.controller)
            encoded = result.getvalue().encode()
            if len(encoded) > MAX_MESSAGE:
                raise ValueError('TRANSPORT_FRAME_INVALID')
            self.wfile.write(encoded)
        except (ValueError, OSError, KeyError, TypeError):
            self.wfile.write(b'{"jsonrpc":"2.0","id":null,"error":{"code":-32000,"message":"TRANSPORT_REFUSED"}}\n')


def exchange(config, request):
    if len(request) > MAX_MESSAGE or not request.endswith(b'\n') or b'\n' in request[:-1]:
        raise ValueError('TRANSPORT_FRAME_INVALID')
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as connection:
        connection.settimeout(600)
        connection.connect(config['socket'])
        connection.sendall(json.dumps({'capability':config['capability']}).encode()+b'\n'+request)
        with connection.makefile('rb') as stream:
            return line(stream)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('serve','client'))
    parser.add_argument('--config', required=True, type=Path)
    args = parser.parse_args()
    config = json.loads(args.config.read_bytes())
    if args.mode == 'serve':
        with Server(config) as server:
            server.serve_forever()
    else:
        for request in sys.stdin.buffer:
            # JSON-RPC notifications have no answer. Forward only requests;
            # initialize and all tool calls still reach the trusted writer.
            value = json.loads(request)
            if 'id' not in value:
                continue
            sys.stdout.buffer.write(exchange(config, request))
            sys.stdout.buffer.flush()


if __name__ == '__main__':
    main()
