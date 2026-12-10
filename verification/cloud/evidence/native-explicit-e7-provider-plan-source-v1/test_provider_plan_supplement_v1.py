"""Additive source-only boundary tests, retaining the first 171-case run unchanged."""
from pathlib import Path
import hashlib
import json
import os
import stat

HERE = Path(__file__).resolve().parent
HARNESS = HERE / 'test_provider_plan.py'
a = HARNESS.lstat()
assert stat.S_ISREG(a.st_mode) and a.st_nlink == 1
with HARNESS.open('rb') as f:
    assert os.fstat(f.fileno()) == a
    harness_raw = f.read()
    assert os.fstat(f.fileno()) == a
assert HARNESS.lstat() == a
assert hashlib.sha256(harness_raw).hexdigest() == 'ca51d5e551eef6b4788a639a59122896f3c94ae8b1a445bfe2a2b686b8183a50'
h = {'__name__': 'retained_test_harness_for_reuse', '__file__': str(HARNESS)}
exec(compile(harness_raw, 'exact retained pure harness', 'exec'), h)
bind, require, check, wire, change = [h[key] for key in ['bind', 'require', 'check', 'wire', 'replace_at']]
bind(HARNESS, 'ca51d5e551eef6b4788a639a59122896f3c94ae8b1a445bfe2a2b686b8183a50')
bind(Path(__file__))
validator_raw = bind(HERE / 'provider_plan.py', 'aa18cdf70b7beeccf10c6467346017c7d4a3362f2ca2eaecfbf234bd8cdecabe')
factory_raw = bind(HERE / 'fixture_factory.py', 'bab2dc49cb7d773c386b253625acabfb0168e909a373253eb9fd7b11ac60c3c8')
schema_raw = bind(HERE / 'schema.json', '12a9a5edfccf76b87824694e8d089fd37f5dc4ae244bfa1e001cb1a939ede9fd')
frontier_raw = bind(h['C'] / 'evidence/native-explicit-e7-source-design-v18/source-frontier.json',
                    '2b31ef124e68e70ea64cac14eee3a1901af5e82f79ee82504141bf3c37ebf1e5')

with h['pure_only']():
    ns, fs = {}, {}
    exec(compile(validator_raw, 'unchanged pure validator', 'exec'), ns)
    exec(compile(factory_raw, 'unchanged synthetic factory', 'exec'), fs)
    plan, blobs = fs['make_fixture'](json.loads(frontier_raw),
        {'frontier': ns['FRONTIER_SHA256'], 'root': ns['ROOT_DESIGN_SHA256'], 'cache': ns['CACHE_CLARIFICATION_SHA256']})
    validate, PlanError = ns['validate_plan'], ns['PlanError']

    def refuses(document, supplied=blobs):
        try:
            validate(frontier_raw, wire(document), supplied)
        except PlanError:
            return True
        return False

    index = next(i for i, row in enumerate(plan['modules'])
                 if sum(imp['module'] == ['Init'] for imp in row['oleanParts'][0]['header']['imports']) == 2)
    original_imports = plan['modules'][index]['oleanParts'][0]['header']['imports']
    init_indices = [i for i, imp in enumerate(original_imports) if imp['module'] == ['Init']]
    for occurrence in init_indices:
        for role_index in range(3):
            shortened = original_imports[:occurrence] + original_imports[occurrence + 1:]
            check('each implicit Init occurrence retained in olean role ' + str((occurrence, role_index)),
                  lambda o=shortened, r=role_index: refuses(change(plan, ['modules', index, 'oleanParts', r, 'header', 'imports'], o)))
    check('both implicit Init occurrences appear in the synthetic source-bound fixture', lambda: len(init_indices) == 2)

    # A valid later provider requires absence of both predicates in every earlier root.
    later = change(plan, ['packageCandidates', 0, 'observations', 0, 'packageDirectoryPresent'], False)
    selected_package = later['packageCandidates'][0]['package'][0]
    old_root, new_root = later['route']['orderedSearchPath']
    later_rows = []
    for row in later['modules']:
        if row['module'][0] != selected_package:
            later_rows.append(row)
            continue
        updated = dict(row, selectedProviderRoot=new_root,
                       selectedOleanPath=new_root + row['selectedOleanPath'][len(old_root):])
        for group in ['oleanParts', 'irParts']:
            updated[group] = [dict(part, path=new_root + part['path'][len(old_root):],
                                   canonicalPath=new_root + part['canonicalPath'][len(old_root):]) for part in row[group]]
        later_rows.append(updated)
    later = change(later, ['modules'], later_rows)
    later_result = validate(frontier_raw, wire(later), blobs)
    check('later root allowed when every earlier prefix predicate is false', lambda:
          later_result['supplied_plan_consistent'] and all(later_result[k] is False for k in ns['FALSE_OUTPUT_KEYS']))
    shadowed = change(later, ['packageCandidates', 0, 'observations', 0, 'packageDirectoryPresent'], True)
    check('present early package directory shadows even a complete later-provider plan', lambda: refuses(shadowed))
    missing = dict(blobs)
    del missing[plan['modules'][0]['oleanParts'][0]['blobId']]
    check('selected missing leaf refuses even when later package predicates are true', lambda: refuses(plan, missing))
    pair_missing = change(plan, ['modules', 0, 'irParts'], plan['modules'][0]['irParts'][1:])
    all_success = change(pair_missing, ['supplierClaims'], dict.fromkeys(plan['supplierClaims'], True))
    check('reported loader success cannot repair missing IR signature role', lambda: refuses(all_success))

    # No binary decoder exists: a consistent empty blob demonstrates the closed
    # authentication boundary instead of pretending to reject compacted garbage.
    part = plan['modules'][0]['irParts'][0]
    empty_blobs = dict(blobs, **{part['blobId']: b''})
    empty_part = dict(part, byteCount=0, sha256=hashlib.sha256(b'').hexdigest(), rereadSha256=hashlib.sha256(b'').hexdigest())
    for key in ['identityBefore', 'identityOpen', 'identityAfter']:
        empty_part[key] = dict(part[key], size=0)
    empty_plan = change(plan, ['modules', 0, 'irParts', 0], empty_part)
    empty_plan = change(empty_plan, ['counts', 'totalBlobBytes'], sum(map(len, empty_blobs.values())))
    empty_result = validate(frontier_raw, wire(empty_plan), empty_blobs)
    check('consistent empty bytes do not become a decoded signature or authenticated producer', lambda:
          empty_result['supplied_plan_consistent'] and empty_result['ModuleData_decoder_implemented'] is False and
          all(empty_result[k] is False for k in ns['FALSE_OUTPUT_KEYS']))
    for field in ['sourceAuditComplete', 'compiledView', 'semanticSupplierSuccess', 'kernelAuditSuccess']:
        check('no semantic success row field ' + field, lambda f=field: refuses(dict(plan, **{f: True})))
    null_headers = change(plan, ['modules', 0, 'irParts', 0, 'header'], None)
    null_result = validate(frontier_raw, wire(null_headers), blobs)
    check('optional absent IR header never authenticates decoding', lambda:
          null_result['supplied_plan_consistent'] and null_result['compiled_metadata_decoding_authenticated'] is False)

    def killed_mutation(old, new):
        require(validator_raw.count(old) == 1, 'unique mutation target')
        mutated = validator_raw.replace(old, new)
        variant = {}
        exec(compile(mutated, 'synthetic in-memory faulty-validator mutation', 'exec'), variant)
        try:
            variant['validate_plan'](frontier_raw, wire(plan), blobs)
        except variant['PlanError']:
            return True
        return False

    check('full fixture detects dropping inherited meta propagation', lambda: killed_mutation(
          b'pending.append((child, inherited_meta or edge_meta))', b'pending.append((child, edge_meta))'))
    check('full fixture detects dropping late false-to-true meta revisits', lambda: killed_mutation(
          b'if name in reached and (reached[name] or not inherited_meta):', b'if name in reached:'))

    schema = json.loads(schema_raw)
    def closed_objects(value):
        if type(value) is dict:
            return (value.get('type') != 'object' or value.get('additionalProperties') is False) and all(closed_objects(v) for v in value.values())
        if type(value) is list:
            return all(closed_objects(v) for v in value)
        return True
    check('every schema object closes unknown fields', lambda: closed_objects(schema))
    check('pure checks attempted no guarded operations', lambda: h['DENIED'] == [])

for path, pin in list(h['PINS'].items()):
    bind(h['R'] / path, pin['sha256'])
failed = [case for case in h['CASES'] if not case['passed']]
result = {'schema': 'native_e7_provider_plan_supplement_cases_v1', 'total': len(h['CASES']),
          'passed': len(h['CASES']) - len(failed), 'failed': failed, 'cases': h['CASES'], 'inputs': h['PINS'],
          'all_input_bytes_rehashed': True, 'seven_identity_fields_unchanged': True,
          'prohibited_operation_attempts': h['DENIED'], 'only_supplied_synthetic_bytes_used': True,
          'validator_source_unchanged': True, 'fixture_source_unchanged': True,
          'no_compacted_bytes_decoded': True, 'actual_provider_observed': False,
          'actual_Lean_compiler_or_supplier_executed': False, 'execution_authorization': False,
          'proof_acceptance': False, 'runtime_acceptance': False, 'resource_acceptance': False, 'full_port_complete': False}
with (HERE / 'supplement-results-v1.json').open('x') as f:
    json.dump(result, f, indent=2, sort_keys=True, allow_nan=False)
    f.write('\n')
print(json.dumps({'cases': len(h['CASES']), 'passed': len(h['CASES']) - len(failed), 'failed': failed,
                  'full_port_complete': False}, sort_keys=True))
require(not failed, 'supplementary cases failed')
