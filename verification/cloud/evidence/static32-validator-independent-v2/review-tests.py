#!/usr/bin/env python3
"""Pure independent static32v2 terminal checks and directory-alias diagnostic."""
import sys
sys.dont_write_bytecode = True
import ast
import contextlib
import fcntl
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch
C = Path(__file__).resolve().parents[2]
E = Path(__file__).resolve().parent
sys.path.insert(0, str(C))
def deny_native(event, args):
    if event == 'open' and args and isinstance(args[0], (str, bytes)):
        p = args[0].decode() if isinstance(args[0], bytes) else args[0]
        if str(Path(p).absolute()).startswith('/workspace/.proof-native/'):
            raise AssertionError('actual native evidence forbidden')
sys.addaudithook(deny_native)
import test_review_hol_static32_v2 as tests
import review_hol_static32_v2 as review
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
expected = {'review_hol_static32.py': '010a500d70242e67695bc348cd8d7f40924651b8e31f0b7d40084c7b3d2cfb0f',
 'review_hol_static32_v2.py': 'fc01b1c8a5f0d5176deaf7d0e93bbd9ff1a47129d73a09faa2f949b04812f135',
 'test_review_hol_static32_v2.py': '56288bfc0a0f421a8dcebdb99e926da52645796afd1d0d9317b9224113295d12',
 'rebuild_hol_static32.py': '14a6cdb9e1c90d07eb51cb0bcb5389f8152d3ac2b803772d0cf155b8ae290445',
 'hol_evidence.py': 'd64aff2e146cdeee8f11af1d85c46eb8d8847d69efbf90264862847a4f12efaa',
 'linux_job.py': 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'}
for n,h in expected.items():
    assert sha(C/n)==h
functions=lambda p:{n.name:ast.dump(n,include_attributes=False) for n in ast.parse(p.read_text()).body if isinstance(n,ast.FunctionDef)}
old,new=functions(C/'review_hol_static32.py'),functions(C/'review_hol_static32_v2.py')
unchanged=['check_boundary','check_policy','natural','finite_seconds','memory_headroom','process_identity','verify_resource_evidence','verify_step']
assert all(old[n]==new[n] for n in unchanged)
diagnostics=[]
class Independent(unittest.TestCase):
    def fixture(self):
        f=tests.IsolatedEvidenceTests('test_complete_isolated_command_evidence');f.setUp();self.addCleanup(f.doCleanups);return f
    def test_original_cached_mutations_all_rejected_by_final_guard(self):
        for field in ('source','output','exe'):
            f=self.fixture();cache={};snap=review.TerminalSnapshot();snap.watch_tree(f.root)
            review.verify_step(f.entry,f.expected,f.root,f.growing,cache)
            getattr(f,field).write_text('persistent late change')
            review.verify_step(f.entry,f.expected,f.root,f.growing,cache)
            with self.assertRaises(ValueError):snap.finish(cache)
    def test_nested_directory_alias_contents_are_not_in_inventory(self):
        f=self.fixture();watched=f.root/'watched';outside=f.root/'outside';watched.mkdir();outside.mkdir()
        original=outside/'original.cma';original.write_text('original')
        (watched/'package').symlink_to(outside,target_is_directory=True)
        snap=review.TerminalSnapshot();snap.watch_tree(watched)
        self.assertNotIn(str(watched/'package/original.cma'),snap.files)
        original.write_text('changed bytes');(outside/'new.cma').write_text('added')
        snap.finish({})
        diagnostics.append({'scope':'watch_tree nested directory alias','persistent_descendant_content_and_addition_accepted':True})
    def test_full_collector_misses_unlisted_addition_under_stable_prefix_alias(self):
        f=self.fixture();build=f.root/'build';prefix=f.root/'prefix';outside=f.root/'package';build.mkdir();outside.mkdir()
        (prefix/'bin').mkdir(parents=True);(prefix/'lib').mkdir()
        (prefix/'lib/pkg').symlink_to(outside,target_is_directory=True)
        original=outside/'original.cma';original.write_text('declared existing library')
        ledger=build/'static32-ledger.json';ledger.write_text('{}')
        result={'inputs':{**f.growing,str(original):sha(original)},'commands':[f.entry],'ledger_sha256':sha(ledger)}
        (build/'static32-result.json').write_text(json.dumps(result));(build/'inputs.json').write_text('{}')
        snap=review.TerminalSnapshot();review.snapshot_evidence(snap,[(build,'static32')],prefix)
        self.assertIn(str(original),snap.files)
        (outside/'new.cmi').write_text('persistent unlisted addition')
        snap.finish({})
        diagnostics.append({'scope':'snapshot_evidence prefix/lib package alias','declared_original_library_is_hashed':True,'new_descendant_artifact_accepted':True})
        original.write_text('declared library changed')
        with self.assertRaises(ValueError):snap.finish({})
    def test_cli_binding_fields_do_not_reread_files_after_terminal_guard(self):
        tree=ast.parse((C/'review_hol_static32_v2.py').read_text())
        main=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='main')
        self.assertFalse(any(isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr in ('sha','read_text','read_bytes') for n in ast.walk(main)))

suite=unittest.defaultTestLoader.loadTestsFromNames(['test_review_hol_static32_v2','test_hol_static32'])
suite.addTests(unittest.defaultTestLoader.loadTestsFromTestCase(Independent))
with contextlib.ExitStack() as guards:
    for obj,attr in ((subprocess,'Popen'),(fcntl,'flock'),(review.linux_job,'run')):
        guards.enter_context(patch.object(obj,attr,side_effect=AssertionError('no process or lock')))
    with (E/'tests.log').open('x') as stream:result=unittest.TextTestRunner(stream=stream,verbosity=2).run(suite)
assert all(sha(C/n)==h for n,h in expected.items())
report={'status':'blocked_untraversed_directory_alias_inventory','tests':result.testsRun,'failures':len(result.failures),'errors':len(result.errors),
 'author_tests':59,'independent_tests':4,'sources_sha256':expected,'unchanged_semantic_function_asts':unchanged,
 'script_sha256':sha(__file__),'tests_log_sha256':sha(E/'tests.log'),'diagnostics':diagnostics,
 'actual_native_evidence_or_proof_process_or_lock':False,'proof_acceptance':False,'full_port_complete':False}
with (E/'diagnostic.json').open('x') as out:json.dump(report,out,indent=2);out.write('\n')
print(json.dumps({k:report[k] for k in ('status','tests','failures','errors','diagnostics')}))
raise SystemExit(0 if result.wasSuccessful() else 1)
