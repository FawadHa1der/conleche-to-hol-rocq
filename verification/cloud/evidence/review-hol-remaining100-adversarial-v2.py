"""Independent V2 source and fictional evidence regression; never runs proof jobs."""
import ast
import copy
import hashlib
import inspect
import io
import json
import os
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT / 'verification/cloud'
DEST = CLOUD / 'evidence/hol-remaining100-independent-source-v2'
sys.path.insert(0, str(CLOUD))

def guard(event, args):
    if event in ('subprocess.Popen', 'os.system', 'os.fork', 'os.posix_spawn', 'os.exec'):
        raise AssertionError('independent review forbids processes')
    if event in ('open', 'os.scandir', 'os.listdir') and args and isinstance(args[0], (str, bytes, os.PathLike)):
        p = os.fsdecode(args[0])
        if '/workspace/.proof-native' in p or p.startswith(('/usr/bin/', '/bin/', '/usr/sbin/', '/sbin/')):
            raise AssertionError('independent review forbids actual native/prefix/build/system-executable access: ' + p)

sys.addaudithook(guard)
import test_hol_remaining100_v2 as f
import hol_remaining100_contract_v1 as c
import hol_remaining100_evidence_v2 as e
import hol_remaining100_snapshot_v2 as s
import review_hol_remaining100_v2 as a

OUTCOMES = []
def sha(path): return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def emit(path, value):
    with Path(path).open('x') as stream:
        stream.write(json.dumps(value, sort_keys=True, indent=2) + '\n')

class IndependentReceipt(f.ReceiptTests):
    def rejected(self, name, mutate, message=None):
        attempt, entry, receipt = self.fixture()
        request = json.loads((attempt / 'request.json').read_text())
        mutate(attempt, entry, receipt, request)
        try:
            snap = s.Snapshot()
            e.verify_command(snap, entry)
            snap.finish()
        except (ValueError, TypeError, KeyError, FileNotFoundError) as error:
            if message:
                self.assertIn(message, str(error))
            OUTCOMES.append({'case': name, 'rejected': True, 'error': type(error).__name__, 'message': str(error)})
            return
        OUTCOMES.append({'case': name, 'rejected': False})
        self.fail('invalid fictional command accepted: ' + name)

    @staticmethod
    def persist(attempt, entry, receipt, request):
        f.js(attempt / 'request.json', request)
        receipt['evidence_files']['request.json'] = sha(attempt / 'request.json')
        f.js(attempt / 'receipt.json', receipt)
        entry['receipt_sha256'] = sha(attempt / 'receipt.json')

def field_case(field, value, target):
    def test(self):
        def mutate(attempt, entry, receipt, request):
            for record in ([receipt, request] if target == 'both' else [request] if target == 'request' else [receipt]):
                current = record
                for key in field[:-1]: current = current[key]
                current[field[-1]] = value
            self.persist(attempt, entry, receipt, request)
        self.rejected(self._testMethodName, mutate)
    return test

for name, field, value, target in [
    ('old_exit_false', ['exit_code'], False, 'receipt'),
    ('old_exit_float', ['exit_code'], 0.0, 'receipt'),
    ('old_schema_true', ['schema'], True, 'both'),
    ('old_schema_float', ['schema'], 1.0, 'both'),
    ('request_schema_true', ['schema'], True, 'request'),
    ('request_schema_float', ['schema'], 1.0, 'request'),
    ('receipt_schema_true', ['schema'], True, 'receipt'),
    ('receipt_schema_float', ['schema'], 1.0, 'receipt'),
    ('child_rusage_false', ['children_peak_rss_kib'], False, 'receipt'),
    ('child_rusage_float', ['children_peak_rss_kib'], 1.0, 'receipt'),
    ('sampled_peak_float', ['sampled_peak_group_rss_bytes'], 100.0, 'receipt'),
    ('minimum_headroom_float', ['minimum_headroom_bytes'], float(20*2**30), 'receipt'),
    ('leader_pid_float', ['leader','pid'], 100.0, 'receipt'),
    ('leader_ticks_bool', ['leader','start_ticks'], True, 'receipt'),
]:
    setattr(IndependentReceipt, 'test_' + name, field_case(field, value, target))
for field in ('proof_acceptance','full_port_complete'):
    for target in ('request','receipt','both'):
        for suffix, value in [('int',0),('float',0.0)]:
            setattr(IndependentReceipt, f'test_{field}_{target}_{suffix}', field_case([field],value,target))
for field, value in [('timeout_seconds',90.0),('rss_cap_bytes',float(2**30)),('reserve_bytes',float(7*2**30))]:
    for target in ('request','receipt','both'):
        setattr(IndependentReceipt, f'test_policy_{field}_{target}', field_case(['policy',field],value,target))

def raw_case(filename, attack, multiline=False):
    def test(self):
        def mutate(attempt, entry, receipt, request):
            path = attempt / filename
            original = path.read_text()
            if attack == 'duplicate':
                key = {'request.json':'schema','receipt.json':'exit_code','samples.jsonl':'elapsed_seconds',
                       'admission.json':'host_available_bytes','final-memory.json':'host_available_bytes'}[filename]
                changed = '{' + json.dumps(key) + ':999,' + original[1:]
            elif attack == 'escaped_duplicate':
                changed = '{"independent":{"k":1,"\\u006b":2},' + original[1:]
            else:
                changed = '{"independent":{"deep":[' + attack + ']},' + original[1:]
            path.write_text(original + changed if multiline else changed)
            if filename != 'receipt.json':
                receipt['evidence_files'][filename] = sha(path)
                f.js(attempt / 'receipt.json', receipt)
            entry['receipt_sha256'] = sha(attempt / 'receipt.json')
        self.rejected(self._testMethodName, mutate, 'duplicate JSON' if 'duplicate' in attack else 'nonfinite JSON')
    return test

for filename in ('request.json','receipt.json','admission.json','final-memory.json','samples.jsonl'):
    for label, attack in [('duplicate','duplicate'),('escaped_duplicate','escaped_duplicate'),('nan','NaN'),
                          ('positive_infinity','Infinity'),('negative_infinity','-Infinity'),
                          ('positive_overflow','1e999'),('negative_overflow','-1e999')]:
        setattr(IndependentReceipt, 'test_raw_' + filename.replace('.','_').replace('-','_') + '_' + label,
                raw_case(filename, attack))
for label, attack in [('duplicate','duplicate'),('escaped_duplicate','escaped_duplicate'),('nan','NaN'),('overflow','1e999')]:
    setattr(IndependentReceipt, 'test_second_sample_line_' + label, raw_case('samples.jsonl',attack,True))

class IndependentCompleted(f.CompletedPipelineTests):
    def run_mutated(self, name):
        cloud, build, dest, patches = self.fixture()
        result_path = build/'remaining100-result.json'
        result = json.loads(result_path.read_text())
        receipt_path = dest/'attempt0/receipt.json'
        receipt = json.loads(receipt_path.read_text())
        if name == 'old_boolean_exit':
            receipt['exit_code'] = False
        elif name == 'old_duplicate_request':
            path = dest/'attempt0/request.json'
            path.write_text('{"schema":999,' + path.read_text()[1:])
            receipt['evidence_files'][path.name] = sha(path)
        elif name == 'last_sample_duplicate':
            receipt_path = dest/'attempt105/receipt.json'
            receipt = json.loads(receipt_path.read_text())
            path = dest/'attempt105/samples.jsonl'
            path.write_text(path.read_text() + '{"elapsed_seconds":2,"elapsed_seconds":2,"memory":{},"members":[]}\n')
            receipt['evidence_files'][path.name] = sha(path)
        elif name == 'ledger_nested_type':
            path = build/'remaining100-ledger.json'
            ledger = json.loads(path.read_text());ledger['terms']['DEFINITION'][7]['free_variables'] = False
            f.js(path,ledger);result['ledger_sha256'] = sha(path)
        elif name == 'initial_scope_float':
            path = build/'inputs.json'
            initial = json.loads(path.read_text());initial['full_port_complete'] = 0.0;f.js(path,initial)
        else: raise AssertionError(name)
        f.js(receipt_path,receipt)
        result['commands'][105 if name == 'last_sample_duplicate' else 0]['receipt_sha256'] = sha(receipt_path)
        f.js(result_path,result)
        for item in patches: item.start()
        try:
            with self.assertRaises(ValueError): a.verify(build,dest)
        finally:
            for item in reversed(patches): item.stop()
        OUTCOMES.append({'case':'completed_'+name,'rejected':True})

def completed_case(name):
    def test(self): self.run_mutated(name)
    return test
for name in ('old_boolean_exit','old_duplicate_request','last_sample_duplicate','ledger_nested_type','initial_scope_float'):
    setattr(IndependentCompleted, 'test_'+name, completed_case(name))

def late_completed_case(filename, style):
    def test(self):
        def mutate(cloud,build,dest):
            path = dest/'attempt0'/filename
            if style == 'content': path.write_text('late independent mutation')
            elif style == 'replacement':
                replacement = dest/'replacement';replacement.write_bytes(path.read_bytes());replacement.replace(path)
            elif style == 'new_member': (dest/'attempt0/unknown.json').write_text('{}')
            elif style == 'alias':
                target = self.root/'same-bytes';target.write_bytes(path.read_bytes());path.unlink();path.symlink_to(target)
            else: raise AssertionError(style)
        with self.assertRaises(ValueError): self.run_fixture(mutate)
        OUTCOMES.append({'case':self._testMethodName,'rejected':True})
    return test
for filename in ('request.json','receipt.json','admission.json','final-memory.json','samples.jsonl'):
    setattr(IndependentCompleted,'test_late_'+filename.replace('.','_').replace('-','_'),late_completed_case(filename,'content'))
for style in ('replacement','new_member','alias'):
    setattr(IndependentCompleted,'test_late_evidence_'+style,late_completed_case('request.json',style))

class IndependentTerminal(f.Isolated):
    def late(self, kind):
        root = self.root/'fictional-prefix';root.mkdir()
        source = root/'known.cmi';source.write_text('same')
        other = root/'other.cmi';other.write_text('same')
        alias = root/'alias';alias.symlink_to(source)
        snap=s.Snapshot();snap.tree(root);original=s.identity;fired=False
        def mutate(path):
            nonlocal fired
            if not fired and inspect.currentframe().f_back.f_code.co_name=='finish':
                fired=True
                if kind=='membership': (root/'unknown.cmo').write_text('late')
                elif kind=='content': source.write_text('late')
                elif kind=='alias': alias.unlink();alias.symlink_to(other)
                else: raise AssertionError(kind)
            return original(path)
        with patch.object(s,'identity',new=mutate):
            with self.assertRaises(ValueError):snap.finish()
        self.assertTrue(fired);OUTCOMES.append({'case':'terminal_'+kind,'rejected':True})
    def test_membership_at_terminal_identity_pass(self):self.late('membership')
    def test_content_at_terminal_identity_pass(self):self.late('content')
    def test_alias_at_terminal_identity_pass(self):self.late('alias')
    def test_dangling_alias_prebyte(self):
        path=self.root/'missing-link';path.symlink_to(self.root/'absent')
        with patch('os.open',side_effect=AssertionError('dangling byte open forbidden')):
            with self.assertRaises(FileNotFoundError):s.Snapshot().file(path)
        OUTCOMES.append({'case':'dangling_alias_prebyte','rejected':True})

def main():
    DEST.mkdir(exist_ok=False)
    delivery=json.loads((CLOUD/'evidence/hol-remaining100-source-v2/delivery.json').read_text())
    freeze=json.loads((CLOUD/'evidence/hol-remaining100-source-v2/freeze.json').read_text())
    oldmanifest=json.loads((CLOUD/'evidence/hol-remaining100-independent-source-v1/manifest.json').read_text())
    pins={**oldmanifest['files'],**freeze['preserved_v1'],**freeze['unchanged_reused_sources'],
          **delivery['source_pins'],**delivery['evidence_pins']}
    pins['verification/cloud/evidence/hol-remaining100-source-v2/delivery.json']='dc2ab9cc6e96a8d688d44b0d674a79f8b0f4ca1f2fce8e25ea630100c58c509f'
    for path,digest in pins.items():
        assert (ROOT/path).is_relative_to(ROOT)
        assert sha(ROOT/path)==digest,('before',path)
    emit(DEST/'candidate-pins-before.json',pins)
    suite=unittest.defaultTestLoader.loadTestsFromModule(f)
    author_count=suite.countTestCases()
    for cls in (IndependentReceipt,IndependentCompleted,IndependentTerminal):
        for name in sorted(cls.__dict__):
            if name.startswith('test_'):suite.addTest(cls(name))
    with patch('fcntl.flock',side_effect=AssertionError('proof lock forbidden')):
        with (DEST/'tests.log').open('x') as log:
            result=unittest.TextTestRunner(stream=log,verbosity=2).run(suite)
    for path,digest in pins.items():assert sha(ROOT/path)==digest,('after',path)
    emit(DEST/'candidate-pins-after.json',pins)
    report={'schema':'hol_remaining100_independent_adversarial_tests_v2','tests':result.testsRun,
            'author_tests':author_count,'independent_tests':result.testsRun-author_count,
            'failures':len(result.failures),'errors':len(result.errors),'attack_outcomes':OUTCOMES,
            'all_candidate_and_v1_pins_unchanged':True,'rehashed_paths':len(pins),
            'scope':'Fictional temporary files; full pipelines substitute source/predecessor/recipe trust callbacks only. No proof evidence.',
            'actual_native_prefix_build_and_system_executable_reads_forbidden':True,
            'process_and_lock_calls_forbidden':True,'proof_acceptance':False,'full_port_complete':False}
    emit(DEST/'tests.json',report)
    print(json.dumps({k:report[k]for k in ('tests','author_tests','independent_tests','failures','errors','rehashed_paths')}))
    raise SystemExit(not result.wasSuccessful())

if __name__=='__main__':main()
