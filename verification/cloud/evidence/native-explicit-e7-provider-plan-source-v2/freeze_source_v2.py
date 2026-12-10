"""Freeze exact retained source and pure results, without original/tool access."""
from pathlib import Path
import hashlib
import json
import os
import stat

HERE = Path(__file__).resolve().parent
R = HERE.parents[3]
C = R / 'verification/cloud'
PINS = {}


def need(condition, message):
    if not condition:
        raise ValueError(message)


def ident(s):
    return [s.st_dev, s.st_ino, s.st_mode, s.st_nlink, s.st_size, s.st_mtime_ns, s.st_ctime_ns]


def bind(path, expected=None):
    p = Path(path)
    need(p.is_relative_to(C) and p.resolve() == p, 'exact retained canonical source/metadata only')
    a = p.lstat()
    need(stat.S_ISREG(a.st_mode) and a.st_nlink == 1 and a.st_size <= 32 * 1024**2, 'bounded single-link retained file')
    fd = os.open(p, os.O_RDONLY | os.O_NOFOLLOW)
    with os.fdopen(fd, 'rb') as f:
        need(ident(os.fstat(f.fileno())) == ident(a), 'open identity')
        raw = f.read()
        need(ident(os.fstat(f.fileno())) == ident(a), 'descriptor identity')
    need(ident(p.lstat()) == ident(a), 'final identity')
    row = {'path': str(p.relative_to(R)), 'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(), 'identity': ident(a)}
    need(expected is None or row['sha256'] == expected, 'exact input hash')
    need(row['path'] not in PINS or PINS[row['path']] == row, 'input changed after binding')
    PINS[row['path']] = row
    return raw


def put(path, value):
    raw = (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()
    with path.open('xb') as f:
        f.write(raw)
    need(bind(path) == raw, 'output full readback')
    return desc(path)


def desc(path):
    row = PINS[str(path.relative_to(R))]
    return {key: row[key] for key in ['path', 'bytes', 'sha256']}


payload_names = [
    'provider_plan.py', 'schema.json', 'fixture_factory.py', 'test_provider_plan.py',
    'test_provider_plan_supplement_v1.py', 'CONTRACT.md', 'SUPPLIER_DESIGN.md',
    'pure-results-v1.json', 'supplement-results-v1.json',
    'pure-test-v1.stdout', 'pure-test-v1.stderr', 'pure-test-v1-tool-collection.json',
    'supplement-test-v1.stdout', 'supplement-test-v1.stderr', 'supplement-test-v1-tool-collection.json',
    'freeze_source_v2.py', 'V2_CORRECTION.md', 'test_candidate_path_bounds_v2.py',
    'candidate-path-bounds-results-v2.json', 'candidate-path-bounds-v2.stdout',
    'candidate-path-bounds-v2.stderr', 'candidate-path-bounds-v2-tool-collection.json']
payload = {name: bind(HERE / name) for name in payload_names}
need(hashlib.sha256(payload['provider_plan.py']).hexdigest() == 'd83988cf29e75f08e0b701e4b43ce39832148e4e0d49996c729903f39a552ed2', 'checked validator')
need(hashlib.sha256(payload['schema.json']).hexdigest() == '12a9a5edfccf76b87824694e8d089fd37f5dc4ae244bfa1e001cb1a939ede9fd', 'checked schema')
need(hashlib.sha256(payload['fixture_factory.py']).hexdigest() == 'bab2dc49cb7d773c386b253625acabfb0168e909a373253eb9fd7b11ac60c3c8', 'checked fixture')

index_root = C / 'evidence/native-explicit-e7-provider-design-portable-index-v1'
index_manifest = json.loads(bind(index_root / 'manifest.json', '4cfc37aa232d383850523dd1a98e48d0a7bb308a26d1f7d431b78a6c8581cd23'))
for row in index_manifest['files']:
    raw = bind(R / row['path'], row['sha256'])
    need(len(raw) == row['bytes'], 'design index member length')
design_files = json.loads(bind(index_root / 'files.json'))['files']
need(len(design_files) == 32, 'compact design input count')
for path, row in design_files.items():
    need(len(bind(R / path, row['sha256'])) == row['bytes'], 'retained design member length')
root = json.loads(bind(C / 'native-explicit-e7-provider-correspondence-root-design-review-v1.json',
                       '8660b819f04ea882c00ee8ed3974fefd47b019cd94e8fa2b4b137bab06cfdc2b'))
need(root['next_pure_validator_source_implementation_authorized'] is True and root['execution_authorization'] is False,
     'only pure source implementation authorized')
for path, digest in root['checked_files'].items():
    # These exact paths belong to the pinned reviewed retained authority record.
    bind(Path(path), digest)

anchors = json.loads(bind(C / 'evidence/native-explicit-e7-provider-correspondence-proposal-v1/source-anchors.json',
                         '39ec3a58dab752a96b25e5b7337006e27d23d615bef6bde8e99e4173a6c9343d'))['anchors']
need(len(anchors) == 17, 'source anchor count')
for row in anchors:
    raw = bind(R / row['path'], row['source_sha256'])
    span = b''.join(raw.splitlines(keepends=True)[row['first_line'] - 1:row['last_line']])
    need(hashlib.sha256(span).hexdigest() == row['span_sha256'], 'retained exact source span')
    need('text' not in row or row['text'].encode() == span, 'retained span text')

# Preserve and mechanically constrain the exact independent-review correction.
old_dir = HERE.with_name('native-explicit-e7-provider-plan-source-v1')
old_core = bind(old_dir / 'provider_plan.py', 'aa18cdf70b7beeccf10c6467346017c7d4a3362f2ca2eaecfbf234bd8cdecabe')
addition = (b"            absolute_path(row['packageDirectoryPath'], 'candidate package directory path')\n"
            b"            absolute_path(row['rootOleanPath'], 'candidate root olean path')\n")
need(payload['provider_plan.py'].count(addition) == 1 and payload['provider_plan.py'].replace(addition,b'') == old_core,
     'only two derived candidate path checks may differ from V1')
for name in ['schema.json','fixture_factory.py','CONTRACT.md','SUPPLIER_DESIGN.md']:
    need(bind(old_dir/name) == payload[name], 'unchanged source contract/schema/fixture')
old_test = bind(old_dir/'test_provider_plan.py')
expected_test = old_test.replace(b"HERE = C / 'evidence/native-explicit-e7-provider-plan-source-v1'",
                                 b"HERE = C / 'evidence/native-explicit-e7-provider-plan-source-v2'")
need(expected_test == payload['test_provider_plan.py'], 'only regression source/output directory relocated')
expected_supp = bind(old_dir/'test_provider_plan_supplement_v1.py').replace(
    b'ca51d5e551eef6b4788a639a59122896f3c94ae8b1a445bfe2a2b686b8183a50',
    hashlib.sha256(payload['test_provider_plan.py']).hexdigest().encode()).replace(
    b'aa18cdf70b7beeccf10c6467346017c7d4a3362f2ca2eaecfbf234bd8cdecabe',
    hashlib.sha256(payload['provider_plan.py']).hexdigest().encode())
need(expected_supp == payload['test_provider_plan_supplement_v1.py'], 'only supplemental source pins updated')
bind(C/'native-explicit-e7-provider-plan-source-v1.json','666e4b4db07a1df8985764293c77c2364421b1b475a51748e4e9626556dec496')
prior_manifest = json.loads(bind(old_dir/'manifest.json','609df6e3d8253b6d61e2110d043278701483c19d07a65982416f15716af88273'))
for row in prior_manifest['files']:
    need(len(bind(R/row['path'],row['sha256'])) == row['bytes'], 'all frozen V1 bytes retained unchanged')
bind(old_dir/'freeze.json','e90edadbf70731e38a4b74f61ccf4bf154f3cefbc9079a144d222b5e616cf887')
bind(C/'evidence/native-explicit-e7-provider-plan-terminal-v1.json','47dc1d0c9b260d46ba26881dd2c875d6a50b40c214cad9fc274948239eb401a4')
bind(C/'evidence/native-explicit-e7-provider-plan-independent-source-v1/candidate-path-bound-probe-v1.json',
     'f417c16d857e2c6bbea0d43a8a8591be32d0574876736616b789b6d1a01deff7')

case_count = 0
for stem, count in [('pure', 171), ('supplement', 21), ('candidate-path-bounds', 25)]:
    result_name = {'pure':'pure-results-v1.json','supplement':'supplement-results-v1.json','candidate-path-bounds':'candidate-path-bounds-results-v2.json'}[stem]
    log_stem = stem + '-test-v1' if stem != 'candidate-path-bounds' else 'candidate-path-bounds-v2'
    result = json.loads(payload[result_name])
    need(result['total'] == result['passed'] == count and result['failed'] == [] and
         len(result['cases']) == count and all(row['passed'] is True for row in result['cases']), 'complete passing pure cases')
    need(result['prohibited_operation_attempts'] == [] and result['only_supplied_synthetic_bytes_used'] is True and
         result['full_port_complete'] is False and result['actual_provider_observed'] is False, 'source-only test boundary')
    for path, row in result['inputs'].items():
        raw = bind(R / path, row['sha256'])
        need(len(raw) == row['bytes'] and PINS[path]['identity'] == row['identity'], 'tested source bytes/identities unchanged')
    stdout = json.loads(payload[log_stem + '.stdout'])
    need(stdout['cases'] == stdout['passed'] == count and stdout['failed'] == [] and
         payload[log_stem + '.stderr'] == b'', 'test logs and cases agree')
    collection = json.loads(payload[log_stem + '-tool-collection.json'])
    need(collection['terminal_exit_code'] == 0 and collection['invocations'][-1]['result']['exit_code'] == 0 and
         collection['source_only'] is True and collection['actual_provider_or_tool_execution'] is False, 'collected terminal test exit')
    case_count += count
positive = json.loads(payload['pure-results-v1.json'])['positive_result']
need(positive['modules_checked'] == 2960 and positive['role_bindings_checked'] == 14800 and
     positive['source_edges_checked'] == 14263 and positive['meta_true_nodes'] == 2447, 'full source-bound fixture')
for key in ['actual_provider_authenticated', 'compiled_correspondence_complete', 'compiled_metadata_decoding_authenticated',
            'IR_producer_authenticated', 'runtime_acceptance', 'proof_acceptance', 'resource_acceptance',
            'full_port_complete', 'execution_authorization', 'actual_supplier_implemented', 'ModuleData_decoder_implemented']:
    need(positive[key] is False, 'actual boundary remains false')

for path, row in list(PINS.items()):
    bind(R / path, row['sha256'])
input_rows = list(PINS.values())
input_pin = put(HERE / 'input-pins.json', {'schema': 'native_e7_provider_plan_source_input_pins_v2',
    'files': input_rows, 'all_rehashed_twice': True, 'seven_identity_fields_unchanged': True,
    'only_retained_repository_source_and_metadata': True, 'full_port_complete': False})
report = {'schema': 'native_explicit_e7_provider_plan_source_report_v2',
          'source_implementation_complete': True, 'V1_source_preserved': True, 'exact_two_line_path_bound_correction': True, 'author_pure_cases_passed': case_count,
          'independent_source_review_complete': False, 'root_source_acceptance': False,
          'modules': 2960, 'required_role_bindings': 14800, 'ordered_source_edges': 14263,
          'meta_true_nodes': 2447, 'retained_source_spans_verified': 17,
          'exact_input_files_rehashed': len(input_rows),
          'source_frontier_sha256': '2b31ef124e68e70ea64cac14eee3a1901af5e82f79ee82504141bf3c37ebf1e5',
          'root_design_sha256': '8660b819f04ea882c00ee8ed3974fefd47b019cd94e8fa2b4b137bab06cfdc2b',
          'cache_clarification_sha256': '32a0b2cecfc5a7a082f1168f1097cc39b8e20440f362d4abd364dfbaf6389245',
          'validator': desc(HERE / 'provider_plan.py'), 'json_schema': desc(HERE / 'schema.json'),
          'positive_supplied_consistency_result': positive,
          'synthetic_blobs_are_not_compacted_data': True, 'no_actual_supplier_or_ModuleData_decoder': True,
          'initial_cache_and_interval_claims_unauthenticated': True,
          'original_artifact_access': False, 'actual_Lean_compiler_or_provider_access': False,
          'process_environment_or_resource_observation': False, 'archive_or_lock_access': False,
          'execution_authorization': False, 'runtime_acceptance': False, 'proof_acceptance': False,
          'compiled_correspondence_complete': False, 'actual_provider_authenticated': False,
          'resource_acceptance': False, 'full_port_complete': False,
          'input_pins': input_pin}
report_pin = put(HERE / 'report.json', report)
members = [desc(HERE / name) for name in payload_names] + [input_pin, report_pin]
files_pin = put(HERE / 'files.json', {'schema': 'native_e7_provider_plan_source_files_v2', 'files': members,
                                    'file_count': len(members), 'file_bytes': sum(row['bytes'] for row in members)})
manifest_pin = put(HERE / 'manifest.json', {'schema': 'native_explicit_e7_provider_plan_source_manifest_v2',
                                         'files': members + [files_pin], 'full_port_complete': False})
freeze_pin = put(HERE / 'freeze.json', {'schema': 'native_explicit_e7_provider_plan_source_freeze_v2',
    'manifest': manifest_pin, 'files': files_pin, 'report': report_pin,
    'frozen_member_count': len(members) + 1, 'frozen_member_bytes': sum(row['bytes'] for row in members) + files_pin['bytes'],
    'author_pure_cases': case_count, 'independent_review_pending': True,
    'terminal_exit_is_bound_by_separate_collection': True, 'full_port_complete': False})
descriptor_pin = put(C / 'native-explicit-e7-provider-plan-source-v2.json', {
    'schema': 'native_explicit_e7_provider_plan_source_candidate_v2', 'freeze': freeze_pin,
    'manifest': manifest_pin, 'report': report_pin, 'author_pure_cases_passed': case_count,
    'imported_modules': 2960, 'required_role_bindings': 14800,
    'independent_source_review_complete': False, 'source_implementation_candidate': True,
    'actual_provider_authenticated': False, 'compiled_correspondence_complete': False,
    'execution_authorization': False, 'runtime_acceptance': False, 'proof_acceptance': False,
    'resource_acceptance': False, 'full_port_complete': False})
for path, row in list(PINS.items()):
    bind(R / path, row['sha256'])
print(json.dumps({'descriptor': descriptor_pin, 'manifest': manifest_pin, 'freeze': freeze_pin,
                  'author_pure_cases': case_count, 'retained_source_spans': len(anchors),
                  'frozen_member_count': len(members) + 1, 'full_port_complete': False}, sort_keys=True))
