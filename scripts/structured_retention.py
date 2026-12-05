"""Persistent locations for sealed packet dependencies and historical pins."""
import argparse
import json
import os
from pathlib import Path

from structured_pass.producer import require, sha
from structured_pass.publication import immutable_file
from structured_pass.investigation import canonical


TEMPORARY_ROOTS = tuple(Path(p) for p in (
    '/tmp', '/private/tmp', '/var/tmp', '/private/var/tmp',
    '/var/folders', '/private/var/folders', '/run/user', '/dev/shm'))


def persistent(path, seen=()):
    """Check the spelling and every symlink hop, not just the final target."""
    require('..' not in Path(path).parts, 'RETENTION_PATH_INVALID')
    path = Path(os.path.abspath(path))
    require(not any(path == root or path.is_relative_to(root) for root in TEMPORARY_ROOTS),
            'RETENTION_PATH_INVALID '+str(path))
    require(path not in seen, 'RETENTION_LINK_CYCLE')
    for prefix in (*reversed(path.parents), path):
        if prefix.is_symlink():
            target = Path(os.readlink(prefix))
            if not target.is_absolute():target = prefix.parent/target
            persistent(target, (*seen, path))
    return path.resolve()


def check_pins(pins, retained=None):
    if retained is None:
        require(all(Path(name).is_file() and sha(name) == digest for name,digest in pins.items()),
                'PAIR_CONFIGURATION_CHANGED')
        return {name:name for name in pins}
    path = persistent(retained['path'])
    require(sha(path) == retained['sha256'], 'PAIR_CONFIGURATION_CHANGED')
    record = json.loads(path.read_bytes())
    require(record['schema'] == 'retained-source-pins-v1' and set(record['files']) == set(pins),
            'PAIR_CONFIGURATION_CHANGED')
    result = {}
    for name, expected in pins.items():
        row = record['files'][name]
        backing = persistent(row['path'])
        require(row['sha256'] == expected and backing.is_file() and sha(backing) == expected,
                'PAIR_CONFIGURATION_CHANGED')
        result[name] = str(backing)
    return result


def retain(pins, destination, copies=None):
    """Freeze purgeable pins; original absolute names are provenance, not lookup paths."""
    destination = persistent(destination)
    require(not destination.exists(), 'RETENTION_ALREADY_PREPARED')
    copies = copies or {}
    require(set(copies) <= set(pins), 'PAIR_CONFIGURATION_CHANGED')
    rows = {}
    for name, expected in pins.items():
        source = Path(copies.get(name, name))
        require(not (source.name == '.credentials.json' or
                source.name == 'auth.json' and 'auth-config' in source.parts), 'CREDENTIAL_RETENTION_FORBIDDEN')
        require(source.is_file() and sha(source) == expected, 'PAIR_CONFIGURATION_CHANGED')
        try:
            persistent(name)
            backing = Path(name)
            require(backing.is_file() and sha(backing) == expected, 'PAIR_CONFIGURATION_CHANGED')
        except ValueError as error:
            if not str(error).startswith('RETENTION_'):raise
            backing = destination/'files'/expected
            immutable_file(backing, source.read_bytes())
        rows[name] = {'path':str(backing), 'sha256':expected}
    index = destination/'pins.json'
    immutable_file(index, canonical({'schema':'retained-source-pins-v1','files':rows}))
    binding = {'path':str(index),'sha256':sha(index)}
    check_pins(pins, binding)
    return binding


def packet_preflight(root, manifest):
    """Location admission supplements a packet's existing hash/integrity checks."""
    root = persistent(root)
    checked = set()
    for name in manifest['files']:
        relative = Path(name)
        require(not relative.is_absolute() and '..' not in relative.parts, 'RETENTION_PATH_INVALID')
        checked.add(str(persistent(root/relative)))
    for name in manifest['external_pins']:
        checked.add(str(persistent(name)))
    for name, target in manifest.get('symlinks', {}).items():
        path = Path(name)
        checked.add(str(persistent(path)))
        target = Path(target)
        checked.add(str(persistent(target if target.is_absolute() else path.parent/target)))
    result={'schema':'packet-retention-check-v1','checked_locations':len(checked),
            'temporary_dependencies':0}
    application=manifest.get('limits',{}).get('application')
    if application is True or isinstance(application,dict) and application.get('proposed'):
        from structured_readiness_verify import packet_check
        result['readiness']=packet_check(root,manifest)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packet', required=True, type=Path)
    args = parser.parse_args()
    print(json.dumps(packet_preflight(args.packet,
        json.loads((args.packet/'MANIFEST.json').read_bytes())), sort_keys=True))


if __name__ == '__main__':main()
