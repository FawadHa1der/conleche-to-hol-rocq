"""Freeze a finite repository-source review; never follow supplied provider paths."""
from pathlib import Path
import ast
import hashlib
import json
import os
import stat

R = Path('/workspace/conleche-to-hol-rocq')
C = 'verification/cloud/'
E = C + 'evidence/'
D = E + 'native-explicit-e7-provider-plan-independent-source-v1/'
V1 = E + 'native-explicit-e7-provider-plan-source-v1/'
V2 = E + 'native-explicit-e7-provider-plan-source-v2/'
P2 = E + 'native-explicit-e7-provider-plan-portable-v2/'
PINS = {}

def read(path, expected=None, size=None):
    assert type(path) is str and path.startswith(C) and str(Path(path)) == path
    assert '..' not in Path(path).parts and Path(path).name != '.env' and Path(path).suffix != '.env'
    p = R / path
    assert p.resolve() == p and p.is_file()
    before = p.lstat()
    assert stat.S_ISREG(before.st_mode) and before.st_nlink == 1
    identity = lambda s: [s.st_dev, s.st_ino, s.st_mode, s.st_nlink, s.st_size, s.st_mtime_ns, s.st_ctime_ns]
    with p.open('rb') as f:
        assert identity(os.fstat(f.fileno())) == identity(before)
        raw = f.read()
        assert identity(os.fstat(f.fileno())) == identity(before)
    assert identity(p.lstat()) == identity(before)
    digest = hashlib.sha256(raw).hexdigest()
    if expected is not None:
        assert digest == expected, path
    if size is not None:
        assert len(raw) == size, path
    row = {'path': path, 'bytes': len(raw), 'sha256': digest}
    if path in PINS:
        assert PINS[path] == row
    PINS[path] = row
    return raw

def document(path, expected=None):
    return json.loads(read(path, expected))

def write(path, value):
    data = (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()
    with (R / path).open('xb') as f:
        f.write(data)
    read(path)
    return PINS[path]

index = document(P2 + 'files.json', '27d956f459fe6f28436eb0133818f6c3bef542f38351831c89c9ab2aa7f0f6cf')
assert index['file_count'] == 94 and len(index['files']) == 94
for row in index['files']:
    read(row['path'], row['sha256'], row['bytes'])
portable_terminal = document(E + 'native-explicit-e7-provider-plan-portable-terminal-v2.json',
    '98165d8c63c8fe99403d82a5a2d053f73038c7277d5bdb9d1712e196d7e34c0e')
assert len(portable_terminal['files']) == 8 and portable_terminal['collected_exit'] == 0
for row in portable_terminal['files']:
    read(row['path'], row['sha256'], row['bytes'])
assert document(P2 + 'manifest.json')['schema'] == 'native_e7_provider_plan_portable_manifest_v2'
assert read(P2 + 'paths.nul') == b''.join(row['path'].encode() + b'\0' for row in index['files'])

candidate_path = C + 'native-explicit-e7-provider-plan-source-v2.json'
document(candidate_path, '8de2516f738dc4b31dcaf3e3b35c74a983904d84d5df4163e456be92a23f2302')
document(V2 + 'manifest.json', 'c619a65428578ac909dc3da2aa90d5902dea77bd0fb58a43701e18ece856da5f')
document(V2 + 'freeze.json', '4445cfbf2019a5deedad54479198555bdbf793bfe71e8bc12cca7b1eda99d576')
terminal = document(E + 'native-explicit-e7-provider-plan-terminal-v2.json',
    '8050d767f5e2e3b2887ea9fce61d856775278586e16bc2e287fd6a9d48b689b4')
assert terminal['collected_terminal_exit'] == 0 and terminal['author_pure_cases'] == 217
for key in ['candidate', 'freeze', 'manifest', 'stderr', 'stdout', 'tool_collection']:
    row = terminal[key]
    read(row['path'], row['sha256'], row['bytes'])

old = read(V1 + 'provider_plan.py', 'aa18cdf70b7beeccf10c6467346017c7d4a3362f2ca2eaecfbf234bd8cdecabe')
new = read(V2 + 'provider_plan.py', 'd83988cf29e75f08e0b701e4b43ce39832148e4e0d49996c729903f39a552ed2')
addition = b"            absolute_path(row['packageDirectoryPath'], 'candidate package directory path')\n            absolute_path(row['rootOleanPath'], 'candidate root olean path')\n"
assert new.count(addition) == 1 and new.replace(addition, b'') == old
for name in ['schema.json', 'fixture_factory.py', 'CONTRACT.md', 'SUPPLIER_DESIGN.md']:
    assert read(V1 + name) == read(V2 + name)
assert read(V1 + 'test_provider_plan.py').replace(b'native-explicit-e7-provider-plan-source-v1', b'native-explicit-e7-provider-plan-source-v2') == read(V2 + 'test_provider_plan.py')
supplement = read(V1 + 'test_provider_plan_supplement_v1.py')
for before, after in [
    (b'ca51d5e551eef6b4788a639a59122896f3c94ae8b1a445bfe2a2b686b8183a50', b'082b0839fa4542e9c69a790633b07c941b456b8965e78e9022b00617e7c66fb9'),
    (b'aa18cdf70b7beeccf10c6467346017c7d4a3362f2ca2eaecfbf234bd8cdecabe', b'd83988cf29e75f08e0b701e4b43ce39832148e4e0d49996c729903f39a552ed2')]:
    supplement = supplement.replace(before, after)
assert supplement == read(V2 + 'test_provider_plan_supplement_v1.py')

review_files = '''author-output-transform.json author-pure-results-v1.json author-supplement-results-v1.json candidate-path-bound-probe-v1.json check-retained-spans.py check-schema-names.py exact-author-reproduction-launch.json exact-author-reproduction-poll1.json exact-author-reproduction-terminal.json exact-candidate-path-probe-launch.json exact-candidate-path-probe-terminal.json exact-independent-test-launch.json exact-independent-test-terminal.json exact-schema-name-check-collection.json exact-retained-span-check-collection.json exact-v2-review-launch.json exact-v2-review-terminal.json independent-test-results-v1.json independent-test-results-v2.json probe-candidate-path-bound-v1.py reproduce-author-tests.py retained-input-pins-v2.json retained-input-pins.json retained-source-spans-v1.json review-v2.py schema-name-pattern-results-v1.json test-independent.py v1-findings.json v2-delta-and-boundary-results.json freeze-review.py'''.split()
for name in review_files:
    read(D + name)
for name, count in [('author-pure-results-v1.json', 171), ('author-supplement-results-v1.json', 21),
                    ('independent-test-results-v1.json', 75), ('independent-test-results-v2.json', 75)]:
    result = document(D + name)
    assert result['total'] == result['passed'] == count
for name, count in [('pure-results-v1.json', 171), ('supplement-results-v1.json', 21), ('candidate-path-bounds-results-v2.json', 25)]:
    result = document(V2 + name)
    assert result['total'] == result['passed'] == count and result['failed'] == []
    assert result['prohibited_operation_attempts'] == [] and result['full_port_complete'] is False
for name in ['pure-test-v1', 'supplement-test-v1', 'candidate-path-bounds-v2']:
    collection = document(V2 + name + '-tool-collection.json')
    assert type(collection['terminal_exit_code']) is int and collection['terminal_exit_code'] == 0
    assert collection['invocations'][-1]['result']['exit_code'] == 0
    assert read(V2 + name + '.stderr') == b''
delta = document(D + 'v2-delta-and-boundary-results.json')
assert len(delta['boundary_cases']) == 10 and all(row['passed'] is True for row in delta['boundary_cases'])
assert delta['prior_counterexample_refused_by_v2'] is True and delta['identical_other_definition_asts'] == 21
assert document(D + 'v1-findings.json')['source_review_passed'] is False
spans = document(D + 'retained-source-spans-v1.json')
assert spans['owner_span_count'] == 17
for row in spans['verified_owner_spans']:
    raw = read(row['path'], row['source_sha256'])
    span = b''.join(raw.splitlines(keepends=True)[row['first_line'] - 1:row['last_line']])
    assert hashlib.sha256(span).hexdigest() == row['span_sha256']

anchors = []
for node in ast.parse(new).body:
    if isinstance(node, (ast.FunctionDef, ast.ClassDef)):
        anchors.append({'name': node.name, 'first_line': node.lineno, 'last_line': node.end_lineno,
                        'ast_sha256': hashlib.sha256(ast.dump(node, include_attributes=False).encode()).hexdigest()})
assert len(anchors) == 22
anchors_ref = write(D + 'retained-source-spans-v2.json', {
    'schema': 'native_e7_provider_plan_independent_source_anchors_v2',
    'validator': PINS[V2 + 'provider_plan.py'], 'definition_anchors': anchors,
    'owner_spans_reference': PINS[D + 'retained-source-spans-v1.json'],
    'whole_owner_and_all_17_span_hashes_reverified': True, 'source_only': True,
    'actual_provider_paths_followed': False, 'full_port_complete': False})

false_keys = ['execution_authorization', 'actual_provider_authenticated', 'actual_cache_and_interval_authenticated',
    'actual_file_observations_authenticated', 'compiled_metadata_decoding_authenticated', 'compiled_correspondence_complete',
    'IR_producer_authenticated', 'noncircular_run_contract_authenticated', 'original_collection_authenticated',
    'runtime_acceptance', 'proof_acceptance', 'resource_acceptance', 'full_port_complete']
findings = [
    {'id': 'E7-V1-DERIVED-PATH-BOUND', 'severity': 'source_contract_defect', 'status': 'resolved_in_exact_V2_bytes',
     'original': PINS[D + 'candidate-path-bound-probe-v1.json'],
     'description': 'V1 accepted a 4096-byte unselected root whose derived candidate paths exceeded the documented path byte limit. V1 remains immutable and is not source-approved.',
     'correction': 'Exactly two absolute_path checks on candidate packageDirectoryPath and rootOleanPath; exact 4096-byte paths pass and over-bound ASCII/UTF8 candidates refuse.'},
    {'id': 'E7-SUPPLIED-HEADER-SCOPE', 'severity': 'bounded_interpretation', 'status': 'documented_no_blocker',
     'description': 'supplied_header_fields_match_source covers the three OLEAN supplied headers. Optional IR supplied headers are type-checked but not forced source-equal; IR_headers_required_source_equal=false. Neither assertion authenticates decoding.'}]
checks = [
    'Closed strict JSON schemas, exact primitive types, duplicate keys, float/nonfinite/BOM/invalid UTF8 and unknown fields rejected; finite repository source authority pins bind the frontier and alias root.',
    'Exact 2960 modules, 14263 ordered source edges, 14800 roles, 4 packages and 2961 graph nodes including alias root; source edge flags and duplicate implicit Init are retained.',
    'Ordered first package-directory/root-olean search-root selection; no selected-leaf fallback. Initial empty same-search-path cache and interval stability are required supplied hypotheses, not observations.',
    'Three OLEAN parts then a separate two-IR group; prior-region prefixes, selected stem, role identity and byte/hash consistency checked. Header source equality applies to three OLEANs only; default ir.sig is permitted.',
    'Independent graph closure/cycle and least fixed-point checks match 2447 meta nodes. Diamond/revisit cases test a late false-to-true path without relying on the author factory as the oracle.',
    'Cross-module inode reuse, malformed prior regions, strict identity fields and before/open/after mismatches refuse. Every supplied all-success claim and even consistent empty blobs still leave all actual authentication flags false.',
    'No provider reader, ModuleData decoder, IR producer authentication or execution authorization is implemented by this pure validator.'
]
limits = [
    'Pure supplied-data source review only; retained source files and synthetic bytes were read. No original provider/artifact paths, actual compiled blobs, compiler/runtime, environment/process/resource scan, archive, shared lock or Git operation was used.',
    'The JSON schema was read and its name-pattern subset checked against 1777 frozen components and 13 boundary cases; no complete external JSON Schema engine conformance claim is made.',
    'V2 author 217 results and exact terminal/source pins were reviewed, not rerun wholesale independently. The independent author reproduction was the V1 192 cases; current V2 independently reran 75 cases plus 10 new boundary cases.',
    'Future authenticated supplier/cache/interval/ordered ModuleData decoder and IR-producer evidence, run contract and original complete tool collection remain required before compiled correspondence or proof acceptance.',
    'No semantic theorem, tactic compilation, kernel audit, runtime correctness, resource admission or full-port completion follows from this report.'
]
md = '''# E7 provider-plan independent source review

The corrected V2 validator passes this bounded source review. Its exact source SHA256 is `d83988cf29e75f08e0b701e4b43ce39832148e4e0d49996c729903f39a552ed2`. This accepts only supplied-data consistency; every actual authentication, execution, compiled correspondence and proof flag remains false.

The initial V1 review found a concrete path-bound defect: a legal 4,096-byte unselected search root produced overlong candidate paths that were compared but not validated. The original acceptance witness and V1 bytes remain frozen. V2 adds exactly two calls validating those derived paths. No other implementation bytes change; the other 21 definition ASTs, schema, fixture factory, contract and supplier design are unchanged. Independent ASCII and UTF-8 fixtures now accept the exact 4,096-byte derived boundary and refuse its successors.

The reviewer read the full pure validator, schema, fixture sources, contract, supplier design, retained source proposal/cache clarification/root review, and selected resolver/reader/writer/import-state owners. Seventeen retained whole-owner/span hashes were independently checked. The exact frozen frontier has 2,960 imported modules, 14,263 ordered edges, 14,800 file roles and four packages. Independent meta closure matches 2,447 true nodes over the 2,961-node graph including the alias root.

The selected route requires supplied empty initial cache and stable search-root interval hypotheses. The resolver selects the first package-root candidate and does not retry another root for a missing selected leaf. The validator preserves the three OLEAN parts and separate two-part IR group, prior-region order, source import flags and duplicate implicit Init entries. `supplied_header_fields_match_source` concerns the three OLEAN supplied headers; optional IR headers are not forced source-equal, and `IR_headers_required_source_equal=false` preserves the default IR-signature case. None of those supplied fields were decoded from a real compacted artifact.

Independent testing reproduced all 192 V1 author cases and passed 75 additional V1 cases. The same 75 independent cases passed against exact V2, with only directory/hash/output substitutions, followed by ten independent ASCII/UTF-8 boundaries. The separately frozen V2 author results record 217 passing cases; these were read and hash-checked, not all independently rerun. Schema name-pattern checks covered 1,777 frozen components plus 13 boundaries. The source review retains the V1 defect as a failed source contract rather than converting its successful witness collection into approval.

Adversarial checks include all 14,800 blobs empty while every supplier-success claim is true, unrelated but well-typed optional IR headers, distant inode aliasing, strict boolean/integer identity distinctions, prior-region corruption, late meta promotion, unknown authority fields and primitive-subclass callback attempts. Consistent fabricated inputs never turn any actual authentication or proof flag true. Guarded fixture execution recorded no prohibited operation attempts.

This review used retained repository sources and synthetic bytes only. It did not read original providers, compiled artifacts, runtime paths, environment/process/resource state, archives or locks, and did not run Lean, a compiler, a kernel or Git. The source supplier remains unimplemented. Actual cache/interval observation, ordered compacted decoding, IR producer authentication, noncircular run-contract and complete original terminal collection are still required. Semantic proof work and recursive kernel audits remain open. `full_port_complete=false`.
'''
narrative_path = C + 'NATIVE_EXPLICIT_E7_PROVIDER_PLAN_INDEPENDENT_SOURCE_REVIEW_V1.md'
with (R / narrative_path).open('x') as f:
    f.write(md)
read(narrative_path)
report_path = C + 'native-explicit-e7-provider-plan-independent-source-review-v1.json'
report = {
    'schema': 'native_explicit_e7_provider_plan_independent_source_review_v1',
    'source_only': True, 'source_review_passed': True, 'reviewed_implementation_version': 2,
    'reviewed_document_schema_version': 'E7ProviderPlanV1', 'blocking_source_findings_current_V2': [],
    'candidate': PINS[candidate_path], 'validator': PINS[V2 + 'provider_plan.py'],
    'author_manifest': PINS[V2 + 'manifest.json'], 'author_freeze': PINS[V2 + 'freeze.json'],
    'root_design': PINS[C + 'native-explicit-e7-provider-correspondence-root-design-review-v1.json'],
    'source_anchors': anchors_ref, 'narrative': PINS[narrative_path],
    'findings': findings, 'checked_contracts': checks, 'limits': limits,
    'independent_results': {'V1_author_cases_reproduced': 192, 'V1_additional_cases': 75,
        'V2_same_independent_cases_rerun': 75, 'V2_new_boundary_cases': 10,
        'V2_author_cases_recorded_and_reviewed': 217, 'frozen_module_name_components_checked': 1777,
        'schema_name_boundary_cases': 13, 'owner_spans_verified': 17,
        'V2_author_whitelist_members_rehashed': 94, 'other_definition_ASTs_unchanged': 21},
    'source_graph': {'imported_modules': 2960, 'nodes_including_alias_root': 2961,
        'ordered_edges': 14263, 'required_roles': 14800, 'meta_true_nodes': 2447},
    'no_prohibited_fixture_operations_observed': True,
    'actual_provider_or_original_artifact_access': False, 'actual_compiler_or_supplier_executed': False,
    'actual_ModuleData_decoder_executed': False, 'root_source_acceptance': False,
    **{key: False for key in false_keys}}
report_ref = write(report_path, report)
for path, pin in list(PINS.items()):
    read(path, pin['sha256'], pin['bytes'])
members = [PINS[path] for path in sorted(PINS)]
manifest_ref = write(D + 'manifest.json', {'schema': 'native_explicit_e7_provider_plan_independent_source_manifest_v1',
    'source_only': True, 'files': members, 'file_count': len(members),
    'file_bytes': sum(row['bytes'] for row in members), 'full_port_complete': False})
freeze_ref = write(D + 'freeze.json', {'schema': 'native_explicit_e7_provider_plan_independent_source_freeze_v1',
    'report': report_ref, 'manifest': manifest_ref, 'source_review_passed': True,
    'reviewed_implementation_version': 2, 'source_only': True,
    'frozen_member_count': len(members), 'terminal_collection_is_separate': True,
    'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False})
print(json.dumps({'report': report_ref, 'manifest': manifest_ref, 'freeze': freeze_ref,
    'members': len(members), 'source_only': True, 'full_port_complete': False}, sort_keys=True))
