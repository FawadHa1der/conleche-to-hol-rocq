#!/usr/bin/env python3
"""Fake-only cumulative review of the strict static32 terminal auditor."""
import sys
sys.dont_write_bytecode = True
import contextlib
import fcntl
import hashlib
import json
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch
C = Path(__file__).resolve().parents[2]
E = Path(__file__).resolve().parent
sys.path.insert(0, str(C))
def deny_native(event, args):
    if event == 'open' and args and isinstance(args[0], (str, bytes)):
        name = args[0].decode() if isinstance(args[0], bytes) else args[0]
        if str(Path(name).absolute()).startswith('/workspace/.proof-native/'):
            raise AssertionError('actual native evidence prohibited')
sys.addaudithook(deny_native)
import test_review_hol_static32_v3 as tests
import review_hol_static32_v3 as review
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
manifest_path = C/'evidence/static32-validator-source-v3/manifest.json'
assert sha(manifest_path) == 'acfd5cc19b7d309c4924e4b23674abad46688ba29baeb1366ebd2b577ab05d5a'
author = json.loads(manifest_path.read_text())
pins = {**author['source_sha256'],
 'review_hol_static32.py':'010a500d70242e67695bc348cd8d7f40924651b8e31f0b7d40084c7b3d2cfb0f',
 'review_hol_static32_v2.py':'fc01b1c8a5f0d5176deaf7d0e93bbd9ff1a47129d73a09faa2f949b04812f135'}
assert all(sha(C/n)==h for n,h in pins.items())
old=(C/'review_hol_static32_v2.py').read_text()
before="        for path in sorted(root.rglob('*')):\n"
after=before+"            if path.is_symlink() and path.is_dir():\n                raise ValueError('nested directory symlink in evidence inventory: ' + str(path))\n"
assert old.count(before)==1 and old.replace(before,after)==(C/'review_hol_static32_v3.py').read_text()

class Independent(unittest.TestCase):
    def fixture(self):
        f=tests.IsolatedEvidenceTests('test_complete_isolated_command_evidence')
        f.setUp();self.addCleanup(f.doCleanups);return f
    def collector(self,f,alias_package=False):
        build=f.root/'build';prefix=f.root/'prefix';outside=f.root/'external'
        build.mkdir();outside.mkdir();(prefix/'bin').mkdir(parents=True);(prefix/'lib').mkdir()
        original=outside/'original.cma';original.write_text('explicitly declared original library')
        if alias_package:(prefix/'lib/package').symlink_to(outside,target_is_directory=True)
        else:(prefix/'lib/original.cma').symlink_to(original)
        ledger=build/'static32-ledger.json';ledger.write_text('{}')
        result={'inputs':{**f.growing,str(original):sha(original)},'commands':[f.entry],'ledger_sha256':sha(ledger)}
        (build/'static32-result.json').write_text(json.dumps(result));(build/'inputs.json').write_text('{}')
        return build,prefix,outside
    def test_all_three_original_cached_file_attacks_reject_at_terminal(self):
        for field in ('source','output','exe'):
            f=self.fixture();cache={};snapshot=review.TerminalSnapshot();snapshot.watch_tree(f.root)
            review.verify_step(f.entry,f.expected,f.root,f.growing,cache)
            getattr(f,field).write_text('late persistent change')
            review.verify_step(f.entry,f.expected,f.root,f.growing,cache)
            with self.assertRaises(ValueError):snapshot.finish(cache)
    def test_full_collector_rejects_precise_v2_unlisted_cmi_alias(self):
        f=self.fixture();build,prefix,outside=self.collector(f,True)
        (outside/'new.cmi').write_text('unlisted added interface')
        snapshot=review.TerminalSnapshot()
        with self.assertRaisesRegex(ValueError,'nested directory symlink'):
            review.snapshot_evidence(snapshot,[(build,'static32')],prefix)
    def test_full_collector_rejects_late_directory_alias(self):
        f=self.fixture();build,prefix,outside=self.collector(f)
        snapshot=review.TerminalSnapshot();review.snapshot_evidence(snapshot,[(build,'static32')],prefix)
        snapshot.finish({})
        (outside/'new.cmi').write_text('late interface')
        (prefix/'lib/late-package').symlink_to(outside,target_is_directory=True)
        with self.assertRaisesRegex(ValueError,'nested directory symlink'):
            snapshot.finish({})
    def test_full_collector_allows_and_binds_supplied_root_and_file_alias(self):
        f=self.fixture();build,prefix,outside=self.collector(f)
        root_alias=f.root/'prefix-alias';root_alias.symlink_to(prefix,target_is_directory=True)
        snapshot=review.TerminalSnapshot();snapshot.watch_alias(root_alias)
        review.snapshot_evidence(snapshot,[(build,'static32')],root_alias)
        snapshot.finish({})
        second=outside/'same-bytes.cma';second.write_bytes((outside/'original.cma').read_bytes())
        file_alias=prefix/'lib/original.cma';file_alias.unlink();file_alias.symlink_to(second)
        with self.assertRaises(ValueError):snapshot.finish({})
    def test_external_ancestor_alias_retarget_same_leaf_is_rejected(self):
        f=self.fixture();a=f.root/'a';b=f.root/'b';a.mkdir();b.mkdir()
        (a/'source').symlink_to(f.source);(b/'source').symlink_to(f.source)
        alias=f.root/'parent-alias';alias.symlink_to(a,target_is_directory=True)
        snapshot=review.TerminalSnapshot();snapshot.watch_file(alias/'source');snapshot.finish({})
        alias.unlink();alias.symlink_to(b,target_is_directory=True)
        with self.assertRaisesRegex(ValueError,'path identity'):snapshot.finish({})

suite=unittest.defaultTestLoader.loadTestsFromNames(['test_review_hol_static32_v3','test_hol_static32'])
suite.addTests(unittest.defaultTestLoader.loadTestsFromTestCase(Independent))
with contextlib.ExitStack() as guards:
    for obj,name in ((subprocess,'Popen'),(fcntl,'flock'),(review.linux_job,'run')):
        guards.enter_context(patch.object(obj,name,side_effect=AssertionError('proof process or lock prohibited')))
    with (E/'tests.log').open('x') as stream:result=unittest.TextTestRunner(stream=stream,verbosity=2).run(suite)
assert all(sha(C/n)==h for n,h in pins.items())
report={'status':'independent_source_tests_passed' if result.wasSuccessful() else 'failed',
 'tests':result.testsRun,'author_tests':65,'independent_tests':5,'failures':len(result.failures),'errors':len(result.errors),
 'source_sha256':pins,'two_line_production_delta_exact':True,'script_sha256':sha(__file__),
 'tests_log_sha256':sha(E/'tests.log'),'actual_native_reads_or_proof_processes_or_locks':False,
 'proof_acceptance':False,'full_port_complete':False}
with (E/'test-results.json').open('x') as out:json.dump(report,out,indent=2);out.write('\n')
print(json.dumps({k:report[k] for k in ('status','tests','failures','errors')}))
raise SystemExit(0 if result.wasSuccessful() else 1)
