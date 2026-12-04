#!/usr/bin/env python3
"""Create source-only launch data. Never imports proof drivers or starts jobs."""
import argparse
import ast
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import shutil

ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT / 'verification/cloud'
BUILD = Path('/workspace/.proof-native/worker-count-decision-main-partial-v1')
PREFIX = Path('/workspace/.proof-native/opam/conleche-linux')
CERT = Path('/workspace/.proof-native/worker-held-count-partial269-v1/partial-result.json')
PLAN = CLOUD / 'worker-count-decision-linux-dependencies-v2.json'
PINS = CLOUD / 'worker-count-decision-linux-source-pins-v2.json'
DRIVER = CLOUD / 'rocq_extend_main_partial.py'
GIB = 1024 ** 3
ANCHORS = {
    str(DRIVER): '1b44c32cb467adc288cc06d108c9eb6cc33251a1c5f862f091884d71f2a88ad2',
    str(PLAN): 'd0c8604262c3186588dfef9c214d0a5d804f348a79125913946eefe08626c34e',
    str(PINS): '8513d8170762a58751251b1597623e7d258827b933ef26830254f28deeefabc4',
    str(CERT): '6f76e7cf89c9b267157ff9d9119d181968ef3a2856c1e745004a4fae4ab676a2',
    str(CERT.parent / 'source-plan.json'): 'da1f0004408f9f71c2c5939d2f7a9264543b995cc47f167a3a0d58a196c1ee73',
    str(CLOUD / 'rocq-main-partial-independent-source-review-v1.json'): '672b1d4d96b05bd7c69ef0592894d83d09c1e118219b57f93cfd12905fc6c9e9',
    str(CLOUD / 'evidence/rocq-main-partial-root-review-v1/root-review.json'): '43cd64228bf88f1afdbb1435c19c29f73660aa2170518bb1aef6a37c6a0dbe2e',
    str(CLOUD / 'worker-stop-independent-review-v1.md'): '3617fd14033937f3b66e4ecf503459301e77d838c70c6b5f2701369dbe1a0b3a',
    str(CLOUD / 'worker-queue-mutex-independent-review-v1.json'): 'd4d3a080030425f4d5195ba242ad96ea20d9646efbb5bfaea20e37d7c23e37b4',
    str(CLOUD / 'worker-wait-prerequisites-independent-plan-review-v1.json'): '3a1a5768491a0abf896dc94f1e370f688933aab57a32661920a77b3ac1c1abdf',
    str(CLOUD / 'worker-held-count-phases-independent-source-review-v1.json'): '73b8b503cfc52be5ece4020c339c051a28a2497a27dab36b56503473e0207fa4',
    str(CLOUD / 'worker-held-count-phases-root-source-review-v1.json'): 'ce7ee54fca432633ae3d15166d69efeda586839be15b5f5cb0444fb6be5fe76d',
    str(CLOUD / 'worker-held-count-phases-repair-independent-source-review-v2.json'): '5bfc413febe7a2acd357732ba0eaae4e2a342f840531be9ede1eed0adece23a3',
    str(CLOUD / 'worker-wait-entry-independent-source-review-v1.json'): '0ae9618672e09af5d709bfb20febcabe6f0bada994864be83846618393aaafc3',
    str(CLOUD / 'worker-held-count-continuation-independent-source-review-v1.json'): 'd239784387d8c9defb813ae3b5c1b34335fa4d352590eba603e79f917e7dd675',
    str(CLOUD / 'worker-count-decision-independent-source-review-v1.json'): 'd4de36111a09964461fc5be35fccd123cf62c2ae78514be1cfb6e14bf11161f8',
    str(CLOUD / 'worker-count-decision-linux-dependencies-v1.json'): 'd0183f0177fa05493a193d3650a05b1631c3efae68cb9980d340fc2c1ea543c0',
    str(CLOUD / 'worker-count-decision-linux-source-pins-v1.json'): '455c14fe3bd5098358bf73c2bf3cc2e56a7eb7cf268d8693b004abf0319dcea2',
    str(CLOUD / 'evidence/worker-held-count-phases-repair-v2/source-preparation.json'): '5484fe88677fcbe031ab07262dbaa112bcbb0d012653dee2ec6ca2c32c80bab2',
    str(CLOUD / 'review_rocq_extension_v3.py'): '35c6196546c0394ee37eb7136a9f73b9d28b31b411d77eb90c2d5aa242778281',
}
SOURCE_REVIEWS = {
    'worker-stop-source-review-v1.md': '82a11052a10e3012c42dc716f798a5910db685eb994741ba2b9339cf8c72a54b',
    'worker-queue-mutex-source-review-v1.md': '42d3ef4cca12c3daab0a1accd96a606b0698934b3a4802f5e832cd642dd2c372',
    'worker-held-count-phases-source-review-v1.md': '74c4765b8b40c2af0e437935d2d7423c711e30d084cf9df6fadcdfb1e61becf0',
    'worker-wait-entry-source-review-v1.md': '8e0c9e3d629cb4679cabcec8bcfd93527f3a3ad565590d83cf95db6362ca0099',
    'worker-held-count-continuation-source-review-v1.md': '2b55342782d24a17b9d81ce06439afeddd975614a1cd9daf3c4d61532943606b',
    'worker-count-decision-source-review-v1.md': '290a3cbadcc36bf19365083610c9ef8564e16510d53e5cb206fd75de37b554c5',
}
ANCHORS.update({str(CLOUD / p): h for p, h in SOURCE_REVIEWS.items()})
PYTHON = {
    'command_token': 'python3',
    'which_path': '/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3',
    'resolved_path': '/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12',
    'sha256': 'fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7',
}


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def read(path):
    return json.loads(Path(path).read_text())


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()


def literals(path):
    """Read literal assignments and arithmetic without executing source."""
    def value(node):
        if isinstance(node, ast.Constant):
            return node.value
        if isinstance(node, ast.Dict):
            return {value(k): value(v) for k, v in zip(node.keys, node.values)}
        if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Mult, ast.Pow)):
            a, b = value(node.left), value(node.right)
            return a * b if isinstance(node.op, ast.Mult) else a ** b
        raise ValueError('nonliteral assignment')
    found = {}
    for node in ast.parse(Path(path).read_text()).body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            try:
                found[node.targets[0].id] = value(node.value)
            except ValueError:
                pass
    return found


def policy(seconds, rss):
    return {'timeout_seconds': seconds, 'rss_cap_bytes': rss,
            'reserve_bytes': 7 * GIB, 'sampling_seconds': 0.1,
            'admission': 'headroom >= RSS cap + reserve',
            'live': 'headroom >= reserve; summed process-group RSS <= cap',
            'warning': 'sampling is not an allocation reservation or hard cgroup limit'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--actual269-review', type=Path)
    parser.add_argument('--actual269-review-sha256')
    parser.add_argument('--freeze-candidate', action='store_true')
    args = parser.parse_args()
    assert bool(args.actual269_review) == bool(args.actual269_review_sha256)
    assert not args.freeze_candidate or args.actual269_review
    assert not BUILD.exists() and not BUILD.is_symlink(), 'destination already exists'
    assert PREFIX.is_dir()
    assert shutil.which('python3') == PYTHON['which_path']
    assert str(Path(PYTHON['which_path']).resolve(strict=True)) == PYTHON['resolved_path']
    assert sha(PYTHON['resolved_path']) == PYTHON['sha256']
    controls = dict(ANCHORS)
    baseline = literals(CLOUD / 'rocq_extend_partial_v3.py')
    driver_data = literals(DRIVER)
    frozen = literals(CLOUD / 'rocq_extend.py')['FROZEN']
    for name, digest in {**driver_data['PINNED'], **frozen}.items():
        controls[str(CLOUD / name)] = digest
    for path, digest in controls.items():
        assert sha(path) == digest, ('control changed', path)
    plan, pins, origin = read(PLAN), read(PINS), read(CERT.parent / 'source-plan.json')
    order, modules = plan['order'], plan['modules']
    assert len(order) == len(set(order)) == len(modules) == len(pins) == 1722
    assert set(order) == set(modules) == set(pins)
    assert pins == {n: r['sha256'] for n, r in modules.items()}
    pos = {n: i for i, n in enumerate(order)}
    for n, row in modules.items():
        source = (ROOT / row['path']).resolve(strict=True)
        assert source.is_relative_to(ROOT / 'rocq') and sha(source) == row['sha256']
        assert all(dep in pos and pos[dep] < pos[n] for dep in row['imports'])
    reached = set()
    def visit(n):
        if n not in reached:
            reached.add(n)
            for dep in modules[n]['imports']:
                visit(dep)
    for target in plan['targets']:
        visit(target)
    assert reached == set(modules)
    reused = set()
    for n in order:
        row, previous = modules[n], origin['modules'].get(n)
        if previous and row['sha256'] == previous['sha256'] and row['imports'] == previous['imports'] and set(row['imports']) <= reused:
            reused.add(n)
    assert len(origin['modules']) == len(reused) == 269
    fresh = [n for n in order if n not in reused]
    assert len(fresh) == 1453
    old = read(CLOUD / 'worker-count-decision-linux-dependencies-v1.json')
    repaired = 'SourceSchedulerQueueActorHeldReadPhases'
    assert modules[repaired]['sha256'] == '9efdaae1fa7e2f453fce1e6ebd99975db6e19d18d38ec0d8d733f3759f9c134d'
    assert old['modules'][repaired]['sha256'] == 'a29f248cf38160b0f02708430e76fe36fe33ab62e56818168e4d895eced24f64'
    old['modules'][repaired]['sha256'] = modules[repaired]['sha256']
    assert old == plan
    six = {n: modules[n]['sha256'] for n in plan['targets'] if n != repaired}
    assert len(six) == 6
    old_pins = read(CLOUD / 'worker-count-decision-linux-source-pins-v1.json')
    assert all(old_pins[n] == h for n, h in six.items())
    cert = read(CERT)
    assert cert['status'] == 'partial_recursive_kernel_certification_passed' and cert['source_modules'] == 269
    assert cert['proof_acceptance'] is False and cert['full_port_complete'] is False
    actual_review = None
    if args.actual269_review:
        review_path = args.actual269_review.resolve(strict=True)
        assert sha(review_path) == args.actual269_review_sha256
        review = read(review_path)
        assert review['certificate'] == str(CERT)
        assert review['certificate_sha256'] == ANCHORS[str(CERT)]
        assert review['source_modules'] == 269 and review['certified_reuse_evidence_review_passed'] is True
        assert review['proof_acceptance'] is False and review['full_port_complete'] is False
        controls[str(review_path)] = args.actual269_review_sha256
        actual_review = {'path': str(review_path), 'sha256': args.actual269_review_sha256}
    profile = driver_data['PROFILE']
    assert profile == {'compile_seconds': 300, 'compile_rss_gib': 12, 'audit_seconds': 3600, 'audit_rss_gib': 16, 'reserve_gib': 7}
    contract = {
        'schema': 'rocq_main_partial_extension_linux_profile_v1', 'fixed_arguments': profile,
        'exact_source_exception': baseline['EXCEPTION'],
        'linux_pending_source_exceptions': [
            {'module': n, 'source_sha256': h, 'original_rss_cap_bytes': 384 * 1024 ** 2,
             'rss_cap_bytes': GIB, 'timeout_seconds': 45,
             'nonmatching_source_policy': 'retain original historical 384 MiB / 45 seconds'}
            for n, h in sorted(baseline['LINUX_PENDING_SOURCE_PINS'].items())],
        'dependency_policy': policy(120, GIB), 'baseline_compile_policy': policy(300, 12 * GIB),
        'historical_compile_policy': policy(45, 384 * 1024 ** 2), 'recursive_kernel_policy': policy(3600, 16 * GIB)}
    request = {'partial_result': str(CERT), 'partial_result_sha256': ANCHORS[str(CERT)],
               'plan': str(PLAN), 'source_pins': str(PINS), 'prefix': str(PREFIX), 'build': str(BUILD),
               'source_root': [], **{k: float(v) for k, v in profile.items()}, 'resource_contract': contract}
    command = ['python3', str(DRIVER), '--partial-result', str(CERT), '--partial-result-sha256', ANCHORS[str(CERT)],
               '--plan', str(PLAN), '--source-pins', str(PINS), '--prefix', str(PREFIX), '--build', str(BUILD)]
    for key, value in profile.items():
        command += ['--' + key.replace('_', '-'), str(value)]
    output = {
        'schema': 'worker_count_decision_main_partial_launch_candidate_v1',
        'recorded_utc': datetime.now(timezone.utc).isoformat(),
        'prepared_by': '/root/obligation_audit/pool_facts_map_review',
        'status': 'concrete_source_only_candidate_pending_root_launch_decision' if actual_review else 'draft_pending_independent_actual269_review',
        'cwd': str(ROOT), 'command_argv': command, 'python': PYTHON,
        'driver_sha256': ANCHORS[str(DRIVER)], 'plan_sha256': ANCHORS[str(PLAN)],
        'source_pins_sha256': ANCHORS[str(PINS)], 'partial_certificate_sha256': ANCHORS[str(CERT)],
        'resource_contract': contract, 'outer_request_expected': request,
        'outer_request_expected_sha256': hashlib.sha256(encoded(request)).hexdigest(),
        'outer_request_serialization': 'UTF-8 json.dumps(indent=2, sort_keys=True) plus one newline; explicit resource CLI arguments parse as floats',
        'outer_request_binding': 'The Main identity binds actual request.json. Root launch and future audit must also compare its exact bytes/hash with this candidate.',
        'source_modules': 1722, 'import_edges': sum(len(r['imports']) for r in modules.values()),
        'expected_reuse': 269, 'expected_compile': 1453, 'expected_recursive_kernel_modules': 1722,
        'source_topology_reuse_candidates': sorted(reused), 'fresh_compile_in_order': fresh,
        'targets': plan['targets'], 'build_path_absent_at_preparation': True,
        'preparation_checks': {'all_current1722_source_hashes_match_complete_plan_and_pins': True,
                               'source_plan_topological_and_exact_target_closure': True,
                               'only_v1_to_v2_plan_change_is_reviewed_source_hash': True,
                               'six_other_draft_sources_unchanged': True,
                               'resource_contract_reconstructed_from_pinned_source_without_importing_drivers': True,
                               'origin_object_receipt_chain_replayed_by_preparer': False,
                               'actual_coqdep_run_by_preparer': False},
        'actual269_independent_review': actual_review,
        'origin_audit_note': 'The preparer checks pinned terminal certificate bytes and source topology only; the separately pinned actual269 review supplies independent execution audit. The launch driver must still replay its unchanged full origin verifier.',
        'repaired_source': {'module': repaired, 'sha256': modules[repaired]['sha256'], 'only_v1_to_v2_plan_change': 'this source hash'},
        'six_unchanged_draft_sources': six,
        'source_review_binding_note': 'Historical v1 held-read and complete-map reviews retain the old a29f source. The pinned repair-v2 review supplies the sole 9ef tactic change and revised complete maps; the other six draft sources are unchanged.',
        'reviewed_controls_sha256': controls,
        'preparation_script_sha256': sha(__file__),
        'prelaunch_requirements': [
            'Root reviews and pins this candidate, assigns the sole serial proof slot, and performs live resource admission.',
            'Recheck exact shutil.which(python3), resolved interpreter and SHA; retain the literal python3 argv token.',
            'Recheck every pinned control/source, original partial269 certificate/review, empty COQPATH/ROCQPATH/OCAMLPARAM/OCAMLRUNPARAM, and absent destination.',
            'No resume, chained origin or reuse from failed extension builds; exact original partial269 only.',
            'Actual coqdep sort and adjacency must reconcile all 1722 modules, then 1453 new compiles and whole1722 recursive kernel must pass.',
            'Ordinary admission requires 19 GiB headroom; kernel admission requires 23 GiB; all inherited pending source policies remain unchanged.'
        ],
        'completed_verifier': {'path': str(CLOUD / 'review_rocq_extension_v3.py'), 'sha256': ANCHORS[str(CLOUD / 'review_rocq_extension_v3.py')],
                              'supports_main_result': False, 'future_reviewed_adapter_or_exact_independent_actual_audit_required': True},
        'scope_limits': ['Conditional successful mutex acquisition and finite modeled schedules; no fairness.',
                         'SleepEntered covers release-and-register only; no wake/reacquisition/wait return/post-wait unlock/recursive completion.',
                         'No all-worker-invariant/foreign outer-PC/native identity/platform/whole-port correspondence completion.'],
        'existing_sources_or_helpers_modified': False, 'proof_lock_acquired': False, 'proof_tools_launched': False,
        'actual_job_started': False, 'execution_attempted': False, 'execution_authorization': False,
        'root_launch_authorized': False, 'ready': False, 'proof_acceptance': False, 'full_port_complete': False,
    }
    for path, digest in controls.items():
        assert sha(path) == digest, ('control changed during preparation', path)
    assert all(sha(ROOT / row['path']) == row['sha256'] for row in modules.values())
    assert not BUILD.exists() and not BUILD.is_symlink()
    with args.output.open('xb') as stream:
        stream.write(encoded(output))
    if args.freeze_candidate:
        args.output.chmod(0o444)
    print(json.dumps({'output': str(args.output), 'sha256': sha(args.output), 'status': output['status'],
                      'request_sha256': output['outer_request_expected_sha256'],
                      'source_modules': 1722, 'potential_reuse': 269, 'potential_compile': 1453,
                      'proof_acceptance': False, 'full_port_complete': False}, indent=2))


if __name__ == '__main__':
    main()
