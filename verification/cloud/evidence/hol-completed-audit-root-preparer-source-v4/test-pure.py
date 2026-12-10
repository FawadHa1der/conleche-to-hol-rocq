"""Source-only tests: selected pure traversal functions and fictional metadata.

The six inert source documents are read as exact source fixtures. No runtime
anchor, preparer main, loader, guard, process or resource function is executed.
"""
from pathlib import Path, PurePosixPath
import ast
import copy
import hashlib
import json
import re
from types import SimpleNamespace

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
E = C / 'evidence'
D = E / 'hol-completed-audit-root-preparer-source-v4'
S3 = E / 'prepare-hol-completed-audit-root-v3.py'
S4 = E / 'prepare-hol-completed-audit-root-v4.py'
L3 = E / 'prepare-hol-completed-audit-root-v3-loader.py'
L4 = E / 'prepare-hol-completed-audit-root-v4-loader.py'
source = S4.read_bytes()
assert hashlib.sha256(source).hexdigest() == '235348cee54bffb1592450097ebe2b42937d2d5bbd1fc6f51a1358639c7124ef'
old = S3.read_bytes()
assert hashlib.sha256(old).hexdigest() == '3d9bc1288ab19d32e50b5a2b601c5db498ba063970f1726b867455ddda6f1177'
nodes = ast.parse(source).body
names = {'require', 'same', 'ref', 'nested_refs', 'nested_control_maps', 'collect_later_inputs'}
selected = [n for n in nodes if isinstance(n, ast.Assign) or isinstance(n, ast.FunctionDef) and n.name in names]
assert {n.name for n in selected if isinstance(n, ast.FunctionDef)} == names
ns = {'Path': PurePosixPath, 'json': json, 're': re}
exec(compile(ast.Module(body=selected, type_ignores=[]), '<selected-pure-v4-functions>', 'exec'), ns)
checks = []
def check(name, predicate):
    assert predicate, name
    checks.append({'name': name, 'passed': True})
def refuse(name, action, fragment=None):
    try:
        action()
    except (ValueError, AssertionError, KeyError) as error:
        if fragment is not None:
            assert fragment in str(error), (name, str(error))
        checks.append({'name': name, 'passed': True, 'refusal': type(error).__name__ + ': ' + str(error)})
    else:
        raise AssertionError('accepted: ' + name)
def descriptor(path, sha='a' * 64):
    return {'path': str(path), 'sha256': sha}
def canonical_bytes(value):
    return (json.dumps(value, sort_keys=True) + '\n').encode()

opaque = json.loads((D / 'opaque-retained-source.json').read_bytes())
check('exact-six-source-allowlist', ns['OPAQUE_RETAINED_SOURCE'] == opaque and len(opaque) == 6)
fixtures = {}
for path, record in opaque.items():
    raw = Path(path).read_bytes()
    check('full-source-bytes:' + path, hashlib.sha256(raw).hexdigest() == record['sha256'])
    document = json.loads(raw)
    check('source-schema:' + path, document['schema'] == record['schema'])
    check('false-proof-flags:' + path, document['proof_acceptance'] is False and document['full_port_complete'] is False)
    fixtures[path] = {'raw': raw, 'sha256': record['sha256'], 'document': document}

class MemorySnapshot:
    """Explicit fictional records; real source fixture bytes are hashed in full."""
    def __init__(self, records):
        self.records, self.files, self.reads, self.bytes_read = records, {}, [], {}
    def add(self, path, sha):
        value = ns['ref'](path, sha); path = value['path']
        ns['require'](path not in self.files or self.files[path] == sha, 'input pin conflict')
        self.files[path] = sha
    def merge(self, values):
        ns['require'](type(values) is dict, 'pin map required')
        for path, sha in values.items():
            self.add(path, sha)
    def document(self, value):
        ns['require'](type(value) is dict and set(value) == {'path', 'sha256'}, 'closed descriptor')
        self.add(value['path'], value['sha256'])
        item = self.records[value['path']]
        ns['require'](item['sha256'] == value['sha256'], 'fixture document hash differs')
        if 'raw' in item:
            ns['require'](hashlib.sha256(item['raw']).hexdigest() == value['sha256'], 'fixture full bytes hash differs')
            self.bytes_read[value['path']] = len(item['raw'])
            answer = json.loads(item['raw'])
        else:
            answer = copy.deepcopy(item['document'])
        self.reads.append(value['path'])
        return answer
    def json(self, path, sha):
        return self.document(descriptor(path, sha))

def fixture(probes):
    # Known 82422 descriptors are literal source constants here; their actual
    # files and declared runtime inputs are never opened by this test.
    failed = copy.deepcopy(ns['FAILED_COLLECTION'])
    receipt = copy.deepcopy(ns['FAILED_RECEIPT'])
    outcome = descriptor(C / 'fictional-outcome.json', 'b' * 64)
    start = descriptor(C / 'fictional-start.json', 'c' * 64)
    records = {failed['path']: {'sha256': failed['sha256'], 'document': {}},
               outcome['path']: {'sha256': outcome['sha256'], 'document': {}},
               start['path']: {'sha256': start['sha256'], 'document': {}},
               receipt['path']: {'sha256': receipt['sha256'], 'document': {'inputs': {}, 'outputs': {}, 'evidence_files': {}}}}
    certificate = {key: descriptor(C / ('fictional-stop-' + key + '.json')) for key in
                   ('original_session_start', 'missing_session_collection', 'persisted_outer_outcome',
                    'source_launcher', 'producer_plan', 'producer_result', 'producer_ledger',
                    'known_lower_bound', 'root_metadata_observation', 'independent_recovery_review')}
    certificate.update(receipt_refs=[], all_known_launcher_pids=[12574, 12577],
                       later_jobs=[{'session_id': 82422, 'collection': failed, 'outcome': outcome,
                                    'launch_start': start, 'receipt_refs': [receipt]}], probes=[])
    for path, item in probes.items():
        records[path] = copy.deepcopy(item)
        certificate['probes'].append(descriptor(path, item['sha256']))
    return MemorySnapshot(records), certificate

def run(probes):
    snapshot, certificate = fixture(probes)
    result = ns['collect_later_inputs'](snapshot, certificate, PurePosixPath(C / 'fictional-baseline.json'))
    return snapshot, result

snapshot, result = run(fixtures)
check('all-six-retained-in-finite-map', all(snapshot.files.get(p) == v['sha256'] for p, v in opaque.items()))
check('all-six-full-source-bytes-read-before-skip', all(snapshot.bytes_read.get(p) == len(fixtures[p]['raw']) for p in opaque))
check('no-inert-descriptor-expansion', set(snapshot.reads) == set(fixtures) | {ns['FAILED_COLLECTION']['path'], ns['FAILED_RECEIPT']['path'], str(C / 'fictional-outcome.json'), str(C / 'fictional-start.json')})
check('known-later-summary-unchanged', result == {'later_job_count': 1, 'later_receipt_count': 1, 'later_session_ids': [82422]})

for index, (path, item) in enumerate(fixtures.items()):
    wrong_path = str(C / ('fictional-copy-' + str(index) + '.json'))
    refuse('opaque-same-hash-wrong-path:' + str(index), lambda p=wrong_path, i=item: run({p: i}), 'exact inert source path differs')
    changed = copy.deepcopy(item); changed['sha256'] = 'd' * 64
    refuse('opaque-right-path-wrong-hash:' + str(index), lambda p=path, i=changed: run({p: i}), 'fixture full bytes hash differs')
    changed = copy.deepcopy(item); changed['raw'] += b' '
    refuse('opaque-content-mutation:' + str(index), lambda p=path, i=changed: run({p: i}), 'fixture full bytes hash differs')
    # Separately exercises the defensive schema comparison after a trusted
    # fixture read; real mismatched source bytes already fail the hash gate.
    expected_schema = ns['OPAQUE_RETAINED_SOURCE'][path]['schema']
    ns['OPAQUE_RETAINED_SOURCE'][path]['schema'] = 'fictional_wrong_schema'
    refuse('opaque-schema-mismatch:' + str(index), lambda p=path, i=item: run({p: i}), 'exact inert source schema differs')
    ns['OPAQUE_RETAINED_SOURCE'][path]['schema'] = expected_schema

fields = ('checked_files', 'input_refs', 'input_pins', 'late_bound_input_pins', 'expected_input_sha256')
for kind in ('collection', 'outcome', 'receipt', 'recovery', 'activation', 'review'):
    for key in fields:
        body = {'schema': 'fictional_actual_' + kind, key: {str(C / 'fictional-input.py'): 'PLACEHOLDER_SHA256'}}
        raw = canonical_bytes(body); path = str(C / ('fictional-' + kind + '-' + key + '.json'))
        refuse('strict-actual-map:' + kind + ':' + key,
               lambda p=path, r=raw: run({p: {'raw': r, 'sha256': hashlib.sha256(r).hexdigest()}}), 'SHA256 required')
for name in ('root-disposition-template.json', 'source-candidate-v999.json'):
    path = str(C / ('fictional-unapproved-' + name))
    raw = canonical_bytes({'schema': next(iter(opaque.values()))['schema'], 'checked_files': {str(C / 'x'): 'OUTER_PEER_REVIEW_SHA256'}})
    refuse('no-name-or-schema-exemption:' + name,
           lambda p=path, r=raw: run({p: {'raw': r, 'sha256': hashlib.sha256(r).hexdigest()}}), 'SHA256 required')

valid = {'schema': 'fictional_actual_review', 'checked_files': {str(C / 'fictional-leaf.py'): 'e' * 64}}
raw = canonical_bytes(valid); path = str(C / 'fictional-valid-review.json')
snapshot, _ = run({path: {'raw': raw, 'sha256': hashlib.sha256(raw).hexdigest()}})
check('ordinary-valid-map-still-merged', snapshot.files.get(str(C / 'fictional-leaf.py')) == 'e' * 64)
for invalid in ([], 'placeholder', {str(C / 'x'): 'not-a-digest'}, {'relative.py': 'a' * 64}):
    refuse('strict-map-shape:' + repr(invalid), lambda v=invalid: ns['nested_control_maps'](MemorySnapshot({}), {'input_pins': v}))

tree3, tree4 = ast.parse(old), ast.parse(source)
def dump(node):
    return ast.dump(node, include_attributes=False)
functions3 = {n.name: n for n in tree3.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
functions4 = {n.name: n for n in tree4.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
check('identical-function-set', set(functions3) == set(functions4))
for name in functions3.keys() - {'collect_later_inputs'}:
    check('unchanged-function:' + name, dump(functions3[name]) == dump(functions4[name]))
f4 = copy.deepcopy(functions4['collect_later_inputs'])
block = f4.body[-2].body[-1].body
check('skip-after-full-document-read', isinstance(block[0], ast.Assign) and ast.unparse(block[0].value) == 'snapshot.document(value)')
check('narrow-added-block-only', len(block) == 6 and isinstance(block[1], ast.Assign) and isinstance(block[2], ast.If) and isinstance(block[3], ast.Expr))
del block[1:4]
check('traversal-identical-after-narrow-block-removal', dump(f4) == dump(functions3['collect_later_inputs']))
constants3 = [n for n in tree3.body if isinstance(n, ast.Assign)]
constants4 = [n for n in tree4.body if isinstance(n, ast.Assign) and not any(isinstance(t, ast.Name) and t.id == 'OPAQUE_RETAINED_SOURCE' for t in n.targets)]
normalized = ast.unparse(ast.Module(body=constants4, type_ignores=[])).replace('prepare-hol-completed-audit-root-v4', 'prepare-hol-completed-audit-root-v3')
check('all-other-constants-unchanged', dump(ast.parse(normalized)) == dump(ast.Module(body=constants3, type_ignores=[])))
loader3, loader4 = L3.read_bytes(), L4.read_bytes()
check('loader-v3-pinned', hashlib.sha256(loader3).hexdigest() == '4e806ef83968d06b2fc2cfe6eafec2410ccfac9021792ca4a8f8dcd41cd40005')
check('loader-v4-pinned', hashlib.sha256(loader4).hexdigest() == '803b190148ea15866c0b805d2a1782ce6831a572907426940a38bcf15068a9ca')
check('loader-only-target-and-sha-changed', loader4.replace(b'prepare-hol-completed-audit-root-v4', b'prepare-hol-completed-audit-root-v3').replace(b'235348cee54bffb1592450097ebe2b42937d2d5bbd1fc6f51a1358639c7124ef', b'3d9bc1288ab19d32e50b5a2b601c5db498ba063970f1726b867455ddda6f1177') == loader3)
finish = next(n for n in functions4['FiniteMetadata'].body if isinstance(n, ast.FunctionDef) and n.name == 'finish')
finish_ns = {}
exec(compile(ast.Module(body=[finish], type_ignores=[]), '<pure-finish-with-mock-capture>', 'exec'), finish_ns)
captured = []
finish_ns['finish'](SimpleNamespace(files={p: item['sha256'] for p, item in opaque.items()}, capture=captured.append))
check('finish-rehash-visits-all-retained-opaque-paths', captured == sorted(opaque))

report = {'schema': 'hol_completed_audit_root_preparer_v4_pure_source_test_v1',
          'passed': True, 'case_count': len(checks), 'cases': checks,
          'source_fixture_paths': sorted(fixtures), 'actual_runtime_metadata_read': False,
          'preparer_main_loader_guard_resource_process_or_auditor_executed': False,
          'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False}
print(json.dumps(report, indent=2, sort_keys=True))
