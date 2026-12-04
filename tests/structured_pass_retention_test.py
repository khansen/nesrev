"""Sealed evidence outlives operating-system temporary cleanup."""
import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'scripts'))
import structured_retention as retention


class RetentionTests(unittest.TestCase):
    def setUp(self):
        (ROOT/'tmp').mkdir(exist_ok=True)
        self.work = tempfile.TemporaryDirectory(dir=ROOT/'tmp', prefix='retention-')
        self.addCleanup(self.work.cleanup)
        self.root = Path(self.work.name)
        self.volatile = tempfile.TemporaryDirectory(prefix='retention-old-')
        self.addCleanup(self.volatile.cleanup)
        self.old = Path(self.volatile.name)/'native.jsonl'
        self.old.write_text('retained native line\n')
        self.pins = {str(self.old):retention.sha(self.old)}

    def test_copy_keeps_identity_and_needs_no_original(self):
        bound = retention.retain(self.pins, self.root/'archive')
        self.old.unlink()
        files = retention.check_pins(self.pins, bound)
        self.assertEqual(Path(files[str(self.old)]).read_text(), 'retained native line\n')
        self.assertEqual(retention.sha(files[str(self.old)]), self.pins[str(self.old)])

    def test_existing_persistent_copy_must_match_and_index_must_be_complete(self):
        copy = self.root/'already-copied';copy.write_bytes(self.old.read_bytes())
        self.old.unlink()
        bound = retention.retain(self.pins, self.root/'archive', {str(self.old):str(copy)})
        index = Path(bound['path']);original = index.read_bytes()
        record = json.loads(original);record['files'] = {}
        index.write_text(json.dumps(record))
        with self.assertRaisesRegex(ValueError,'PAIR_CONFIGURATION_CHANGED'):
            retention.check_pins(self.pins,bound)
        changed = {**bound,'sha256':retention.sha(index)}
        with self.assertRaisesRegex(ValueError,'PAIR_CONFIGURATION_CHANGED'):
            retention.check_pins(self.pins,changed)
        index.write_bytes(original)
        backing = Path(retention.check_pins(self.pins,bound)[str(self.old)])
        backing.unlink()
        with self.assertRaisesRegex(ValueError,'PAIR_CONFIGURATION_CHANGED'):
            retention.check_pins(self.pins,bound)
        copy.write_text('wrong copy')
        with self.assertRaisesRegex(ValueError,'PAIR_CONFIGURATION_CHANGED'):
            retention.retain(self.pins,self.root/'wrong',{str(self.old):str(copy)})

    def test_packets_refuse_temporary_files_and_both_sides_of_links(self):
        stable = self.root/'stable';stable.write_text('stable')
        manifest = {'files':{'stable':retention.sha(stable)},'external_pins':{},'symlinks':{}}
        self.assertEqual(retention.packet_preflight(self.root,manifest)['temporary_dependencies'],0)
        for path in (self.old,Path('/private/tmp/missing'),Path('/tmp/missing'),
                     Path('/private/var/folders/example/T/missing'),Path('/var/tmp/missing')):
            with self.subTest(path=path),self.assertRaisesRegex(ValueError,'RETENTION_PATH_INVALID'):
                retention.packet_preflight(self.root,{**manifest,'external_pins':{str(path):'0'*64}})
        alias = self.root/'alias';alias.symlink_to(self.old)
        with self.assertRaisesRegex(ValueError,'RETENTION_PATH_INVALID'):
            retention.packet_preflight(self.root,{**manifest,'files':{'alias':'0'*64}})
        alias.unlink()
        hop = self.old.parent/'hop';hop.symlink_to(stable)
        alias.symlink_to(hop)
        self.assertEqual(alias.resolve(),stable)
        with self.assertRaisesRegex(ValueError,'RETENTION_PATH_INVALID'):
            retention.packet_preflight(self.root,{**manifest,'external_pins':{str(alias):'0'*64}})
        with self.assertRaisesRegex(ValueError,'RETENTION_PATH_INVALID'):
            retention.packet_preflight(self.root,{**manifest,'symlinks':{str(stable):str(self.old)}})
        alias.unlink();alias.symlink_to(stable)
        retention.packet_preflight(self.root,{**manifest,'symlinks':{str(alias):str(stable)}})
        with self.assertRaisesRegex(ValueError,'RETENTION_PATH_INVALID'):
            retention.packet_preflight(self.root,{**manifest,'files':{'../outside':'0'*64}})

    def test_symlink_cycle_and_temporary_archive_are_refused(self):
        a=self.root/'a';b=self.root/'b';a.symlink_to(b);b.symlink_to(a)
        with self.assertRaisesRegex(ValueError,'RETENTION_LINK_CYCLE'):
            retention.persistent(a)
        with self.assertRaisesRegex(ValueError,'RETENTION_PATH_INVALID'):
            retention.retain(self.pins,self.old.parent/'archive')

    def test_credential_payload_is_not_archived(self):
        home=self.old.parent/'auth-config';home.mkdir()
        credential=home/'auth.json';credential.write_text('synthetic credential fixture')
        with self.assertRaisesRegex(ValueError,'CREDENTIAL_RETENTION_FORBIDDEN'):
            retention.retain({str(credential):retention.sha(credential)},self.root/'archive')


if __name__ == '__main__':unittest.main()
