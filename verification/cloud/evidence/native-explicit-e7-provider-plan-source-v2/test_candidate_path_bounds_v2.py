"""Guarded ASCII/UTF8 byte-bound tests and retained V1 defect witnesses."""
from pathlib import Path
import hashlib
import json
import os
import stat

HERE = Path(__file__).resolve().parent
HARNESS = HERE / 'test_provider_plan.py'
a = HARNESS.lstat()
assert stat.S_ISREG(a.st_mode) and a.st_nlink == 1
def ident(s):
    return [s.st_dev, s.st_ino, s.st_mode, s.st_nlink, s.st_size, s.st_mtime_ns, s.st_ctime_ns]
with HARNESS.open('rb') as f:
    assert ident(os.fstat(f.fileno())) == ident(a)
    raw = f.read()
    assert ident(os.fstat(f.fileno())) == ident(a)
assert ident(HARNESS.lstat()) == ident(a)
assert hashlib.sha256(raw).hexdigest() == '082b0839fa4542e9c69a790633b07c941b456b8965e78e9022b00617e7c66fb9'
h = {'__name__': 'retained_path_bound_harness', '__file__': str(HARNESS)}
exec(compile(raw, 'retained guarded harness', 'exec'), h)
bind, require, check, wire, change = [h[k] for k in ['bind', 'require', 'check', 'wire', 'replace_at']]
bind(HARNESS, '082b0839fa4542e9c69a790633b07c941b456b8965e78e9022b00617e7c66fb9')
bind(Path(__file__))
old_path = h['C'] / 'evidence/native-explicit-e7-provider-plan-source-v1/provider_plan.py'
old_raw = bind(old_path, 'aa18cdf70b7beeccf10c6467346017c7d4a3362f2ca2eaecfbf234bd8cdecabe')
new_raw = bind(HERE / 'provider_plan.py', 'd83988cf29e75f08e0b701e4b43ce39832148e4e0d49996c729903f39a552ed2')
factory = bind(HERE / 'fixture_factory.py', 'bab2dc49cb7d773c386b253625acabfb0168e909a373253eb9fd7b11ac60c3c8')
bind(HERE / 'schema.json', '12a9a5edfccf76b87824694e8d089fd37f5dc4ae244bfa1e001cb1a939ede9fd')
frontier_raw = bind(h['C'] / 'evidence/native-explicit-e7-source-design-v18/source-frontier.json',
                    '2b31ef124e68e70ea64cac14eee3a1901af5e82f79ee82504141bf3c37ebf1e5')
with h['pure_only']():
    old, new, fs = {}, {}, {}
    exec(compile(old_raw, 'retained V1 defect witness', 'exec'), old)
    exec(compile(new_raw, 'V2 narrow bound correction', 'exec'), new)
    exec(compile(factory, 'full synthetic fixture', 'exec'), fs)
    plan, blobs = fs['make_fixture'](json.loads(frontier_raw),
        {'frontier': new['FRONTIER_SHA256'], 'root': new['ROOT_DESIGN_SHA256'], 'cache': new['CACHE_CLARIFICATION_SHA256']})
    insertion = (b"            absolute_path(row['packageDirectoryPath'], 'candidate package directory path')\n"
                 b"            absolute_path(row['rootOleanPath'], 'candidate root olean path')\n")
    check('exact two-line semantic delta from retained V1', lambda: new_raw.count(insertion) == 1 and new_raw.replace(insertion, b'') == old_raw)

    def replaced_root(root):
        value = change(plan, ['route', 'orderedSearchPath', 1], root)
        packages = []
        for row in value['packageCandidates']:
            package = row['package'][0]
            observations = list(row['observations'])
            observations[1] = dict(observations[1], searchRoot=root,
                packageDirectoryPath=root + '/' + package, rootOleanPath=root + '/' + package + '.olean')
            packages.append(dict(row, observations=observations))
        return change(value, ['packageCandidates'], packages)

    def make_root(size, unicode):
        return '/' + ('é' * ((size - 1) // 2) + 'x' * ((size - 1) % 2) if unicode else 'x' * (size - 1))

    def passes(document):
        result = new['validate_plan'](frontier_raw, wire(document), blobs)
        return result['supplied_plan_consistent'] and all(result[k] is False for k in new['FALSE_OUTPUT_KEYS'])

    def refuses(document):
        try:
            new['validate_plan'](frontier_raw, wire(document), blobs)
        except new['PlanError']:
            return True
        return False

    for unicode in [False, True]:
        kind = 'UTF8' if unicode else 'ASCII'
        for size in [4080, 4081]:
            document = replaced_root(make_root(size, unicode))
            check(kind + ' root bytes ' + str(size) + ' fits every derived candidate', lambda d=document: passes(d))
        for size in [4082, 4087, 4088, 4095, 4096, 4097]:
            document = replaced_root(make_root(size, unicode))
            check(kind + ' root bytes ' + str(size) + ' rejects oversized derived path or root', lambda d=document: refuses(d))
        witness = replaced_root(make_root(4096, unicode))
        old_result = old['validate_plan'](frontier_raw, wire(witness), blobs)
        check(kind + ' retained V1 witness accepts overlong unselected candidate paths', lambda:
              old_result['supplied_plan_consistent'] and all(old_result[k] is False for k in old['FALSE_OUTPUT_KEYS']))
        check(kind + ' V2 refuses the exact retained V1 defect witness', lambda w=witness: refuses(w))
    exact = replaced_root(make_root(4081, False))
    check('largest accepted derived candidate is exactly 4096 UTF8 bytes', lambda:
          max(len(row['observations'][1][key].encode()) for row in exact['packageCandidates']
              for key in ['packageDirectoryPath', 'rootOleanPath']) == 4096)
    unicode_over = replaced_root(make_root(4082, True))
    check('multibyte case fits character limit but exceeds UTF8 byte bound', lambda:
          len(unicode_over['packageCandidates'][0]['observations'][1]['rootOleanPath']) < 4096 and
          len(unicode_over['packageCandidates'][0]['observations'][1]['rootOleanPath'].encode()) == 4097)
    check('both candidate path fields receive normalized absolute-path validation', lambda:
          all(new_raw.count(line) == 1 for line in insertion.splitlines(keepends=True)))
    check('no guarded filesystem/process/network/environment access attempted', lambda: h['DENIED'] == [])

for path, pin in list(h['PINS'].items()):
    bind(h['R'] / path, pin['sha256'])
failed = [row for row in h['CASES'] if not row['passed']]
result = {'schema': 'native_e7_provider_plan_candidate_path_bounds_v2',
          'total': len(h['CASES']), 'passed': len(h['CASES']) - len(failed), 'failed': failed,
          'cases': h['CASES'], 'inputs': h['PINS'], 'all_input_bytes_rehashed': True,
          'seven_identity_fields_unchanged': True, 'prohibited_operation_attempts': h['DENIED'],
          'only_supplied_synthetic_bytes_used': True, 'retained_V1_unchanged': True,
          'actual_provider_observed': False, 'actual_Lean_compiler_or_supplier_executed': False,
          'execution_authorization': False, 'compiled_correspondence_complete': False,
          'proof_acceptance': False, 'runtime_acceptance': False, 'resource_acceptance': False,
          'full_port_complete': False}
with (HERE / 'candidate-path-bounds-results-v2.json').open('x') as f:
    json.dump(result, f, indent=2, sort_keys=True, allow_nan=False)
    f.write('\n')
print(json.dumps({'cases': len(h['CASES']), 'passed': len(h['CASES']) - len(failed),
                  'failed': failed, 'full_port_complete': False}, sort_keys=True))
require(not failed, 'candidate-path boundary cases failed')
