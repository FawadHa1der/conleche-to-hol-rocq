#!/usr/bin/env python3
"""Hash-bound Main auditor source clearance; no actual Main evidence access."""
import ast
import datetime
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
CLOUD = ROOT / 'verification/cloud'
HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(CLOUD))


def forbid(event, args):
    if event == 'open' and isinstance(args[0], (str, bytes)) and '/.proof-native/' in str(args[0]):
        raise AssertionError('actual native evidence reads forbidden')
    if event in ('subprocess.Popen', 'os.system', 'os.fork', 'os.forkpty', 'os.posix_spawn'):
        raise AssertionError('real processes forbidden')


sys.addaudithook(forbid)
import review_rocq_main_extension as review


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def read(path):
    return json.loads(Path(path).read_text())


pins = {
    'review_rocq_main_extension.py': '573652ed38905ccb81738244aac410e0e2ecffe7197f6281414ffb1d31becd44',
    'test_review_rocq_main_extension.py': 'f4bba5f4270222aaf91cd7961422502d1742ab1d9877505cf6787313edfd6ad6',
    'ROCQ_MAIN_COMPLETED_AUDIT_V1.md': 'dc4a25f4e7923093ab3f66e948999cd75c7b2938b13f11dc1ec4207cf944980f',
    **review.PINNED,
}
for name, digest in pins.items():
    assert sha(CLOUD / name) == digest
freeze = CLOUD / 'evidence/rocq-main-auditor-source-v1'
assert sha(freeze / 'source-preparation.json') == '482844da23d2461d255c92979ede3b038a41f754d33fd405682fec6b7d721706'
manifest = read(freeze / 'source-preparation.json')
for name, digest in manifest['files_sha256'].items():
    assert sha(freeze / name) == sha(CLOUD / name) == digest
assert sha(freeze / 'development-tests-v1.log') == manifest['synthetic_test_log_sha256']
assert sha(freeze / 'generate.py') == manifest['development_generator_sha256']

# Independently check that the frozen, reviewed derivation produces the exact candidate.
# The sole final output-with and print are excluded; only source strings/ASTs are constructed.
generator = ast.parse((freeze / 'generate.py').read_text())
writes = [node for node in generator.body if isinstance(node, ast.With)]
assert len(writes) == 1 and writes[0] is generator.body[-2]
assert isinstance(generator.body[-1], ast.Expr) and isinstance(generator.body[-1].value, ast.Call)
assert isinstance(generator.body[-1].value.func, ast.Name) and generator.body[-1].value.func.id == 'print'
pure = ast.Module(body=generator.body[:-2], type_ignores=[])
namespace = {}
exec(compile(pure, str(freeze / 'generate.py'), 'exec'), namespace)
assert namespace['header'] + namespace['function'] + namespace['main'] == (CLOUD / 'review_rocq_main_extension.py').read_text()
candidate_ast = ast.parse((CLOUD / 'review_rocq_main_extension.py').read_text())
attribute_assignments = [node for node in ast.walk(candidate_ast) if isinstance(node, ast.Assign)
                         and any(isinstance(target, ast.Attribute) for target in node.targets)]
assert len(attribute_assignments) == 1
assert ast.unparse(attribute_assignments[0]) == 'sys.dont_write_bytecode = True'
assert 'is_partial' not in namespace['function'] and 'check_launch(' not in namespace['function']
assert 'monkeypatch' not in namespace['function'] and 'exec(' not in namespace['function']
assert review.Audit is review.reviewed.Audit
assert review.check_receipt is review.reviewed.check_receipt
assert review.snapshot_index is review.reviewed.snapshot_index
assert review.inherited_policies is review.reviewed.inherited_policies
assert review.partial.PROFILE == {'compile_seconds': 300, 'compile_rss_gib': 12,
                                  'audit_seconds': 3600, 'audit_rss_gib': 16, 'reserve_gib': 7}
assert review.partial.compile_policy('IndependentOrdinaryModule', '0' * 64) == review.policy(300, 12 * review.GIB, 7 * review.GIB)
for name in review.full.fresh.PUSH + review.full.fresh.WRITER:
    known = review.partial.LINUX_PENDING_SOURCE_PINS.get(name, review.partial.EXCEPTION['source_sha256'])
    for digest in (known, '0' * 64):
        assert review.partial.compile_policy(name, digest) == review.partial.baseline.compile_policy(name, digest)
contract = review.partial.resource_contract()
assert contract['recursive_kernel_policy'] == review.policy(3600, 16 * review.GIB, 7 * review.GIB)
assert contract['dependency_policy'] == review.policy(120, review.GIB, 7 * review.GIB)

first = CLOUD / 'evidence/rocq-main-auditor-independent-source-v1'
first_result = read(first / 'test-result.json')
assert sha(first / 'tests.log') == first_result['tests_log_sha256']
assert sha(first / 'run_tests.py') == first_result['script_sha256']
first_lines = (first / 'tests.log').read_text().splitlines()
author_lines = [line for line in first_lines if '(test_review_rocq_main_extension.MainAuditTests.' in line]
assert len(author_lines) == 22 and all(line.endswith(' ... ok') for line in author_lines)
second_result = read(HERE / 'test-result.json')
assert sha(HERE / 'tests.log') == second_result['tests_log_sha256']
assert sha(HERE / 'run_tests.py') == second_result['script_sha256']
assert second_result['passed'] is True and second_result['tests_run'] == 3
for name, digest in pins.items():
    assert sha(CLOUD / name) == digest

report = {
    'schema': 'rocq_main_completed_auditor_independent_source_review_v1',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'reviewer': '/root/worker_wait',
    'status': 'frozen573652_source_and_isolated_adversarial_tests_cleared_for_readonly_terminal_audit',
    'blocking_findings': [], 'pins_sha256': pins,
    'author_source_freeze_sha256': sha(freeze / 'source-preparation.json'),
    'source_review_script_sha256': sha(Path(__file__)),
    'exact_plain_source_derivation_from_pinned35c_verified': True,
    'immutable_imported_helpers_and_producers_unchanged': True,
    'imported_dispatcher_or_globals_monkeypatched': False,
    'mandatory_explicit_anchors': ['result_sha256', 'identity_sha256', 'request_sha256'],
    'ordinary_compile_policy': review.policy(300, 12 * review.GIB, 7 * review.GIB),
    'kernel_policy': contract['recursive_kernel_policy'],
    'historical_pending_source_dispatch_and_hash_fallback_equal_to_frozen0e7': True,
    'reviewed_guards': [
        'Only exact1b44 producer, Main result filename/schema and successful complete recursive-kernel status accepted; all primitive false flags required.',
        'Exact request key set, finite positive primitive resources, source-root list and caller anchors; resume/chaining/unsupported producer formats rejected.',
        'Complete external/staged source plan and pin maps, allowed lexical source paths, current/staged source hashes and exact whole target closure.',
        'Partial certificate explicitly anchors preflight and ultimate original identity before original external provenance aliases are canonicalized; both original and partial directory topologies retained.',
        'Frozen5172/0e7 partial verification checks original compilation/dependency/version provenance, partial copies and kernel certificate; original generations remain required.',
        'Transitive unchanged-closure reuse computed from source/import identity; complete snapshots and copy records include ultimate compile marker/receipt, partial copy/preflight/kernel, current dependency marker/object hashes.',
        'Exact Main identity reconstruction binds request, resource contract, source controls, extra0e7 helper, full runtime/toolchain inventory and origin index.',
        'Authoritative recorded coqdep order and adjacency checked against plan before source/object/compiled/copy/attempt exact-set inventories.',
        'All current compile receipts and marker policies use exact Main12GiB/300s or unchanged pending-source selectors; kernel16GiB/3600s, dependency1GiB/120s and reserve7GiB.',
        'Whole new target recursive coqchk required even all-reused, with all four unsafe categories empty and full source/object/control inputs.',
        'Exact terminal command sequence/counts/schema/identity/certificate reconstruction, plus original-origin replay again before full evidence/file-set/tree/topology rehash.',
        'Final complete prefix inventory equality, code guards and lexical alias bindings checked again after inventory; no atomic snapshot or writer-lock claim.',
        'Read-only adapter has no filesystem writes, producer execution, copy preparation, proof process or lock; report is stdout only and never an eligible origin certificate.',
    ],
    'tests': {
        'author_cases_passed_independently': 22,
        'additional_independent_cases_passed': 3,
        'additional_cases': ['self-consistently rehashed false coqdep adjacency', 'partial object byte mutation after second origin verification', 'unsupported reanchored resume request'],
        'initial_fixture_attempt': 'All22 author and two independent tests passed. The added late-object mutation hit mode0444; preserved v1 log records that harness PermissionError. V2 only makes the fake object writable before audit and all3 independent cases pass.',
        'first_log_sha256': sha(first / 'tests.log'), 'corrected_independent_log_sha256': sha(HERE / 'tests.log'),
        'auditor_filesystem_writes': 0, 'real_process_proof_or_lock_calls': 0,
    },
    'actual_main_build_or_evidence_read': False,
    'actual_main_audit_executed': False,
    'proof_acceptance': False, 'full_port_complete': False, 'usable_as_origin': False,
    'scope': 'Source/fixture clearance only. Coordinator terminal confirmation and independently pinned actual result/identity/request are still required before actual read-only Main audit. No mathematical correspondence acceptance.',
}
output = CLOUD / 'rocq-main-completed-auditor-independent-source-review-v1.json'
with output.open('x') as stream:
    json.dump(report, stream, indent=2, sort_keys=True)
    stream.write('\n')
for path in HERE.iterdir():
    if path.is_file():
        path.chmod(0o444)
print(json.dumps({'report': str(output.relative_to(ROOT)), 'sha256': sha(output),
                  'author_tests_passed': 22, 'independent_tests_passed': 3,
                  'actual_main_evidence_read': False}, indent=2))
