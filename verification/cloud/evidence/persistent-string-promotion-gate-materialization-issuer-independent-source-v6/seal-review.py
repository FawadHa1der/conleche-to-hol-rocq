"""Seal the independent finite source review; no runtime issuer or nested map read."""
import datetime
import hashlib
import json
from pathlib import Path

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
H = E / 'persistent-string-promotion-gate-materialization-issuer-independent-source-v6'
A = E / 'persistent-string-promotion-gate-materialization-root-post-source-v6/issuer-v6'
SOURCE = E / 'persistent-string-promotion-gate-materialization-root-launch-v6/issue-request.py'
SOURCE_SHA = 'e854952a3bd9a894094eae69a5564e8bce5d011faf04e7701aeb9a3bf4ad0baf'
M_SHA = '1a1de0ba3e4bb653237526340e67b37cc5dd117a877adcbade568a3d2f6f91c8'
F_SHA = 'a2f007ee498450ffa7bbe94b5f4c43a2b4e8744a48f7dec9c57b07e0420649ae'
pins = {}
checks = []
def check(name, value):
    assert value, name
    checks.append(name)
def read(path, expected=None):
    path = Path(path)
    assert path.is_relative_to(C)
    raw = path.read_bytes()
    assert len(raw) <= 16 * 2**20
    digest = hashlib.sha256(raw).hexdigest()
    assert expected is None or digest == expected, str(path)
    assert str(path) not in pins or pins[str(path)] == digest
    pins[str(path)] = digest
    return raw
def doc(path, expected=None):
    return json.loads(read(path, expected))
def ref(path):
    return {'path': str(path), 'sha256': pins[str(path)]}
def save(path, value):
    raw = (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()
    with path.open('xb') as stream:
        stream.write(raw)
    return {'path': str(path), 'sha256': hashlib.sha256(raw).hexdigest()}
details = doc(H / 'results.json')
check('61 independent static and pure-expression checks passed', details['total'] == 61 and details['positive'] == 11 and details['refusal'] == 50)
for path, digest in details['checked_files'].items():
    read(path, digest)
author_manifest = doc(A / 'source-manifest.json', M_SHA)
author_freeze = doc(A / 'source-freeze.json', F_SHA)
total = 0
for path, digest in author_manifest['files'].items():
    total += len(read(path, digest))
check('all19 author finite pins and121871bytes match', len(author_manifest['files']) == author_manifest['file_count'] == 19 and total == author_manifest['total_bytes'] == 121871)
check('author freeze binds exact manifest and candidate', author_freeze['source_manifest'] == ref(A / 'source-manifest.json') and author_freeze['candidate_sha256'] == SOURCE_SHA)
check('author freeze preserves14rules15occurrences3definitions', author_freeze['literal_substitution_rules'] == 14 and author_freeze['literal_substitution_occurrences'] == 15 and author_freeze['unchanged_definitions'] == ['doc', 'ref', 'save'])
author_checks = doc(A / 'final-source-checks.json', author_freeze['final_source_checks']['sha256'])
check('79 author source cases are bound without rerunning', author_checks['source_review_passed'] is True and author_checks['check_count'] == author_freeze['author_source_check_count'] == 79)
for record in (author_manifest, author_freeze, author_checks):
    check('author record retains false authority ' + record['schema'], all(record[key] is False for key in ('execution_authorization', 'proof_acceptance', 'full_port_complete')))
dispatches = {}
for name, chunk, command, budget in (
    ('generation-tool-return.json', '9d2c61', 'python -I -B ' + str(A.parent / 'build-source.py') + ' issue ' + str(A / 'parameters.resolved.json'), 2500),
    ('check-tool-return.json', 'a5dc47', 'python -I -B ' + str(A / 'check-final-source.py'), 2500),
    ('freeze-tool-return.json', 'a13f54', 'python -I -B ' + str(A / 'freeze-source.py'), 1500),
):
    record = doc(A / name)
    check('exact author source command and successful return ' + chunk,
          record['arguments'] == {'cmd': command, 'workdir': str(R), 'max_output_tokens': budget}
          and record['tool_result']['chunk_id'] == chunk and type(record['tool_result']['exit_code']) is int
          and record['tool_result']['exit_code'] == 0 and 'session_id' not in record['tool_result'])
    dispatches[name] = json.loads(record['tool_result']['output'])
check('author generation stdout matches exact source', dispatches['generation-tool-return.json']['files'] == {str(SOURCE): SOURCE_SHA} and dispatches['generation-tool-return.json']['stage'] == 'issue')
check('author check stdout binds79cases and exact report', dispatches['check-tool-return.json']['passed'] == 79 and dispatches['check-tool-return.json']['report'] == ref(A / 'final-source-checks.json'))
check('author freeze stdout binds exact finite packet', dispatches['freeze-tool-return.json']['source_manifest'] == ref(A / 'source-manifest.json') and dispatches['freeze-tool-return.json']['source_freeze'] == ref(A / 'source-freeze.json'))
context = doc(A / 'source-context.json')
check('five late arguments retain source-only unresolved status', context['remaining_actual_arguments_resolved'] is False and context['late_arguments'] == ['capsule_sha256', 'independent_boundary_report_sha256', 'boundary_actual_acceptance_sha256', 'capsule_input_count', 'capsule_input_stat_bytes'])
check('actual capture acceptance remains exactb085', context['selected_capture_acceptance_sha256'] == 'b0855bf10f00e5787264921cbf4f040e18da320ae973ebc09008d8621c3b449a')
app_pins = {
    str(E / 'persistent-string-promotion-capture-v8-source-applicability-v1/source-applicability.json'): '923b00cc3c0a2d1184459d88e4282e20b68c70ee16f9801dc1338a922bf8ae07',
    str(C / 'persistent-string-promotion-capture-v8-source-applicability-independent-review-v1.json'): 'f7f148523b1995129d4c4bc0e2200a27667e3b63c48ef6fa17ede63b3c617f48',
    str(C / 'persistent-string-promotion-capture-v8-source-applicability-root-review-v1.json'): 'c8df6b0312d81da02faaf77c90e1af7862b831f35333b3f6f7335271cc92b7cf',
}
check('selected V8 applicability author peer root descriptors are explicit', all(pins.get(path) == digest for path, digest in app_pins.items()) and context['selected_capture_v8_applicability_root_sha256'] == app_pins[str(C / 'persistent-string-promotion-capture-v8-source-applicability-root-review-v1.json')])
own_dispatch = doc(H / 'audit-dispatch.json')
check('independent61check exact command and return', own_dispatch['tool'] == 'exec_command' and own_dispatch['arguments'] == {'cmd': 'python -I -B verification/cloud/evidence/persistent-string-promotion-gate-materialization-issuer-independent-source-v6/audit.py', 'workdir': str(R), 'max_output_tokens': 2500} and own_dispatch['tool_result']['chunk_id'] == 'c41f7a' and own_dispatch['tool_result']['exit_code'] == 0)
check('independent stdout matches61 checks and candidate', json.loads(own_dispatch['tool_result']['output'])['total'] == details['total'] and json.loads(own_dispatch['tool_result']['output'])['source'] == ref(SOURCE))
read(H / 'audit.py')
read(H / 'seal-review.py')
final_details = save(H / 'final-checks.json', {'schema': 'persistent_string_promotion_gate_materialization_issuer_independent_final_checks_v6', 'checks': checks, 'final_check_count': len(checks), 'initial_check_count': details['total'], 'independent_total': len(checks) + details['total'], 'source': ref(SOURCE), 'actual_issuer_executed': False, 'proof_acceptance': False, 'full_port_complete': False})
read(final_details['path'], final_details['sha256'])
manifest = save(H / 'manifest.json', {'schema': 'persistent_string_promotion_gate_materialization_issuer_independent_manifest_v6', 'checked_files': dict(sorted(pins.items())), 'source': ref(SOURCE), 'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False})
freeze = save(H / 'freeze.json', {'schema': 'persistent_string_promotion_gate_materialization_issuer_independent_freeze_v6', 'manifest': manifest, 'source': ref(SOURCE), 'independent_checks_passed': len(checks) + details['total'], 'actual_issuer_executed': False, 'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False})
review = save(C / 'persistent-string-promotion-gate-materialization-issuer-independent-source-review-v6.json', {
    'schema': 'persistent_string_promotion_gate_materialization_issuer_independent_source_review_v6',
    'reviewer': 'gen5_route_author', 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'source_review_passed': True, 'blocking_findings': [], 'source': ref(SOURCE),
    'author_manifest': ref(A / 'source-manifest.json'), 'author_freeze': ref(A / 'source-freeze.json'),
    'independent_manifest': manifest, 'independent_freeze': freeze, 'details': final_details,
    'independent_checks_passed': len(checks) + details['total'], 'author_checks_bound_not_rerun': 79,
    'checked_files': dict(sorted(pins.items())),
    'verification': {'closed_substitution_rules': 14, 'changed_literal_occurrences': 15, 'unchanged_complete_functions': 3,
                     'remaining_module_bytes_and_AST_unchanged': True, 'five_late_argument_validation_preserved': True,
                     'resource_stat_caps_and_exact_dispatch_unchanged': True, 'V8_applicability_closure_explicit': True},
    'scope': 'Narrow source successor of the V5 root writer request issuer; pure argument, evidence-join and command-render expressions only.',
    'limitations': ['No candidate top-level, issuer helper, request issuance, physical payload/stat census, process/resource read, gate writer or proof command ran.',
                    'Only the finite source/metadata map was read; nested checked_files and input_refs were not followed. Actual capture acceptance is previously issued root metadata, not a new acceptance by this review.',
                    'The separate post-helper clearance remains unchanged. Actual boundary hashes and capsule census are future issuer inputs.'],
    'actual_metadata_accepted_by_this_review': False, 'actual_request_writer_gate_or_proof_executed': False,
    'execution_authorization': False, 'compiler_launch_authorized': False, 'proof_acceptance': False, 'full_port_complete': False,
})
print(json.dumps({'review': review, 'manifest': manifest, 'freeze': freeze, 'independent_checks_passed': len(checks) + details['total'], 'finite_pins': len(pins)}, sort_keys=True))
