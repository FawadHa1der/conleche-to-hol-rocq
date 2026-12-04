#!/usr/bin/env python3
"""Freeze the source-only694 v3 successor after one explicit proof argument repair.

No live origin, prefix, build, object, archive blob, proof tool or lock is read
or used. The real producer must replay its original certificate verifier later.
"""
import argparse
import ast
import copy
import difflib
from datetime import datetime, timezone
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT / 'verification/cloud'
DEST = CLOUD / 'evidence/persistent-string-promotion-launch-source-v3'
PLAN = CLOUD / 'persistent-string-promotion-linux-dependencies-v3.json'
PINS = CLOUD / 'persistent-string-promotion-linux-source-pins-v3.json'
CANDIDATE = CLOUD / 'persistent-string-promotion-launch-candidate-v3.json'
BUILD = Path('/workspace/.proof-native/linux-persistent-string-promotion-v3')
ORIGIN = Path('/workspace/.proof-native/linux-push-writer-partial583-v1')
GENERATED = Path('/workspace/.proof-native/linux-generated')
DRIVER = CLOUD / 'rocq_extend_partial_v3.py'
OLD = CLOUD / 'persistent-string-promotion-launch-candidate-v2.json'
SCOPE = CLOUD / 'PERSISTENT_STRING_PROMOTION_LAUNCH_V3_SCOPE.md'
REPAIRED = 'AguaLArenaTypedNamePersistentOps'
BEFORE_SHA = 'd888115241b22c1cfad175bf0dd973c9343d11eab162e0fd7ad5042b5f1a289a'
AFTER_SHA = '805e7aaf0b864bbbebafe7e19dac2c90dfbd36c84af9e524b2be1891e8f785a9'
ANCHORS = {
    'name-persistent-fresh-argument-repair-v1.json': 'a91ce5ef59683e3a25e403cc2a156fe076b9a6fa0ebd1b64b31bc48e65352e96',
    'persistent-string-promotion-launch-candidate-v2.json': '668b73a46e6c29d4236b3321c9f4f0cc3cd21349e0bed5f4680c2af24196f727',
    'persistent-string-promotion-linux-dependencies-v2.json': 'ebba1539a7b58caa946c8986f3dab6a2d17ee40119ae2a640ccbd8374dcc65e4',
    'persistent-string-promotion-linux-source-pins-v2.json': 'a425c3e8e87d892d3137bf7f357d3694c22f7b4fca2378f7a69778adde7c67fc',
    'evidence/persistent-string-promotion-launch-source-v2/manifest.json': 'd8f380748f0549a08fc3902bb49b9ac5fefa85c9ac123f0b4b3e6ad5d5953e76',
    'evidence/name-promotion-reader-f5-source-v1/manifest.json': '8b8d799e8d42b69282445af4ea49dae2c1b2f5c48bce87c2784cd0dfb7721de8',
    'name-promotion-reader-f5-source-preparation-v1.json': 'e499c2cc7e2337cac4561af600ac5a1001743bb0a26f4766a824dbe111cf3b09',
    'name-promotion-reader-f5-linux-dependencies-v1.json': 'c6968e184ff1e7680adf58561aa450af67ed8f9b37a64f6b4a23e3cba6e977f9',
    'name-promotion-reader-f5-linux-source-pins-v1.json': 'c393c54bce0a9ead83922302d17ca0f59f0dfc1294a8c31653401d6bf199ce24',
    'name-promotion-memo-f4-linux-dependencies-v2.json': '0c47f87c28455b988cfeeec01dc2b312976509fc8b25d7c93991b9a7750c6d1e',
    'name-promotion-memo-f4-linux-source-pins-v2.json': 'ec0542dfa0aed3ce579c991fbd0afc6763818daf6aa61129c58099766b2f3246',
    'name-promotion-memo-f4-linux-dependencies-v1.json': '8afbaf4a54929c7f9b24d43b98fbbdc2a5b481586347f7ce417c7d43cbbac7d5',
    'name-promotion-memo-f4-linux-source-pins-v1.json': 'a33d56e0cd8809794767d550cbab8674e8c24c55f98cd77569248690fa1c91f3',
    'persistent-string-promotion-launch-candidate-v1.json': '30c42c69a7ebec8f1e9729b76659cdaccec104d6e58861968bacedf8ba133ebc',
    'persistent-string-promotion-launch-independent-review-v1.json': '124d8ca80733692ebfb0c58328f66d6ca7172a0ddb18b337fb699154dceb2e34',
    'evidence/persistent-string-promotion-launch-source-v1/manifest.json': 'a04b0120b44e29cd75a0bbea6e987cc52b72123c6ad8415ec16d0eae54a41f6c',
    'name-live-slice-kind-repair-v1.json': 'a152d5a84f1429957fcc810f7c92c38e9ab8ed41a13e14d254410147d0fdeaf1',
    'evidence/name-live-slice-kind-repair-v1/AguaLArenaNameLiveSliceFrame.v': '3e78d1fa9113b13d221a9d20afe18c8d2170bdaf3ed6fbe0bbbb7799e35b4d1d',
    'persistent-string-promotion-linux-dependencies-v1.json': '14148af783dbc1a0e3ba20bba62814054593725bce09fa2fd44030deb24d2fcb',
    'persistent-string-promotion-linux-source-pins-v1.json': 'b9e253015bb7cc778edb6a4f19435ff458835f933da23ce9b14c5a23e1fdd73e',
    'persistent-string-promotion-root-source-review-v1.json': '7f3d24b0af25a1b419276a43cc3af4654be3f98797aa597715efc7d86121e53a',
    'persistent-string-promotion-independent-source-review-v1.json': '064678b8236af98c9f5b3defaf1f5e9a7982c116a0c1a2df380d3ad1187dfb76',
    'persistent-string-promotion-independent-map-review-v1.json': '2d4df64744cf37764dbc542f29acbdf94ddc5d83d8e6d4b9ac391de320f8eec9',
    'evidence/persistent-string-promotion-source-v1/manifest.json': 'f1f2aa974e625f5bbb21392ab1ce33ac9005158c05629c57f281fccb715a510b',
    'persistent-string-promotion-source-preparation-v1.json': 'c2d04adee650b0b4f2de4a595304adf10df75e6945f2bacf3f9d141d72a883a6',
    'name-physical-reflag-linux-dependencies-v2.json': '3634487922c10dde4324cc64e185cbd77136ff55a301393474d7de34ff98dee4',
    'name-physical-reflag-linux-source-pins-v2.json': '8145e657f18f48ad2c55dd696ed5218d9d39b7babd3bd064a8d4c20dfc0ec7ba',
    'name-physical-reflag-launch-candidate-v2.json': '317ba489b8e9be22f113ecbee44e84f44ad11ff0c0239da3e820c47efcfd6306',
    'name-physical-reflag-root-launch-plan-v2.json': 'a78dce863293c2ecb1ce79963e8e6ea99d7bae7b9b1a491da3db5685fe2c8928',
    'name-physical-reflag-launch-independent-review-v2.json': '3a17b3d3ecee4d924620322ebd4718924309f328cdf656f1967a2d0b4a3216f9',
    'name-physical-reflag-launch-v2-original-anchor-addendum-v1.json': 'b10264082de4a1fb342c339511b0f70932fe37cca3bb8f63808a9f96240a1d72',
    'evidence/name-physical-reflag-launch-source-v2/manifest.json': '631a8cb22e2ca80e48ff3901e57a74601fde86d4b86457b220c06ac9954f48c4',
    'evidence/partial583-independent-v1/actual-review-v1.json': '83513e12f0a1c6be369c5250eb8d4f07266a078b26bca1af81a158d1b24ed332',
}


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(path):
    with Path(path).open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()


def read(path):
    return json.loads(Path(path).read_bytes())


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()


def write(path, value):
    with Path(path).open('xb') as handle:
        handle.write(encoded(value))
        handle.flush()
        os.fsync(handle.fileno())


def blocked(*args, **kwargs):
    raise RuntimeError('proof process, live verifier, or proof lock forbidden in source-only preparation')


def main():
    subprocess.Popen = blocked
    fcntl.flock = blocked
    for path in (DEST, CANDIDATE, PLAN, PINS):
        need(not path.exists() and not path.is_symlink(), 'new evidence destination exists')
    controls = {str(CLOUD / name): digest for name, digest in ANCHORS.items()}
    for path, digest in controls.items():
        need(sha(path) == digest, 'anchor changed: ' + path)
    old = read(OLD)
    # Keep external original-certificate anchors as historical references only.
    external_anchors = copy.deepcopy(old['historical_original_anchors_not_reopened'])
    need(len(external_anchors) == 2 and all(Path(path).parent == ORIGIN for path in external_anchors),
         'wrong historical original anchors')
    for path, digest in old['reviewed_controls_sha256'].items():
        if Path(path).is_relative_to(ROOT):
            controls[path] = digest
        else:
            need(Path(path).parent == ORIGIN, 'unexpected external historical anchor')
            external_anchors[path] = digest
    for manifest in (
        CLOUD / 'evidence/name-physical-reflag-launch-source-v1/manifest.json',
        CLOUD / 'evidence/name-physical-reflag-launch-source-v2/manifest.json',
        CLOUD / 'evidence/persistent-string-promotion-source-v1/manifest.json',
        CLOUD / 'evidence/persistent-string-promotion-launch-source-v1/manifest.json',
        CLOUD / 'evidence/persistent-string-promotion-launch-source-v2/manifest.json',
        CLOUD / 'evidence/name-promotion-reader-f5-source-v1/manifest.json',
    ):
        need(sha(manifest) == controls[str(manifest)], 'manifest anchor changed')
        for relative, digest in read(manifest)['files'].items():
            path = ROOT / relative
            need(path.is_relative_to(ROOT), 'manifest escaped repository')
            need(str(path) not in controls or controls[str(path)] == digest, 'inconsistent control pin')
            controls[str(path)] = digest
    controls[str(Path(__file__))] = sha(__file__)
    controls[str(SCOPE)] = sha(SCOPE)
    for path, digest in controls.items():
        need(sha(path) == digest, 'frozen control changed: ' + path)

    sys.path.insert(0, str(CLOUD))
    import review_rocq_extension_v3 as reviewer
    import rocq_dependencies as deps
    import linux_job
    linux_job.run = blocked
    driver, extension = reviewer.partial, reviewer.full
    for module in (driver, extension, driver.partial, extension.fresh):
        module.main = blocked
    extension.execute = blocked
    driver.verify_origin = blocked
    driver.partial.verify_certificate = blocked
    need(sha(DRIVER) == '0e7ad07f9dd7793d0dafed45026bcf71df2aff287386f9954a8e5a60d3590417', 'wrong frozen producer')

    prior_plan = read(CLOUD / 'persistent-string-promotion-linux-dependencies-v2.json')
    prior_pins = read(CLOUD / 'persistent-string-promotion-linux-source-pins-v2.json')
    need(prior_pins == {name: row['sha256'] for name, row in prior_plan['modules'].items()}, 'old pins incomplete')
    need(prior_pins[REPAIRED] == BEFORE_SHA, 'wrong historical repaired-source pin')
    historical_path = CLOUD / 'evidence/persistent-string-promotion-source-v1/AguaLArenaTypedNamePersistentOps.v'
    need(sha(historical_path) == BEFORE_SHA, 'wrong historical source bytes')
    current_path = ROOT / prior_plan['modules'][REPAIRED]['path']
    repair = read(CLOUD / 'name-persistent-fresh-argument-repair-v1.json')
    need(repair['before_sha256'] == BEFORE_SHA and repair['after_sha256'] == AFTER_SHA, 'repair pin mismatch')
    old_bytes, new_bytes = historical_path.read_bytes(), current_path.read_bytes()
    old_step = b' apply n_at_new_absent;apply n_fresh_at_new;[exact n_persistent_tier|exact Cap].'
    new_step = b' exact(n_at_new_absent(nPers st)v(nPersistentFresh st v)\n  (n_fresh_at_new(nPers st)v(HW 0)n_persistent_tier Cap)).'
    need(old_bytes.count(old_step) == 1 and old_bytes.replace(old_step, new_step) == new_bytes,
         'source change is not the single authorized explicit proof term')
    need(sha(current_path) == AFTER_SHA, 'current source does not match root repair')
    helpers = ROOT / 'rocq/AguaLArenaTypedNameInternTables.v'
    helper_text = helpers.read_text()
    need('Theorem n_at_new_absent tb w h : nAtNew tb w h=true -> nTableGet tb h=None.' in helper_text,
         'helper absent signature changed')
    need('Theorem n_fresh_at_new tb w tr : 0<=HU tr<2 ->' in helper_text
         and 'Z.of_nat(nTableSizeOf tb w)<nameIndexCap -> nAtNew tb w(nFreshHandle tb w tr)=true.' in helper_text,
         'helper fresh signature changed')
    analogous = ROOT / 'rocq/AguaLArenaTypedNameInternAppend.v'
    need('pose proof(n_at_new_absent(nSelected st)w(nStoreFresh st w)At)as Absent.' in analogous.read_text(),
         'analogous explicit helper application changed')
    plan = copy.deepcopy(prior_plan)
    plan['modules'][REPAIRED]['sha256'] = AFTER_SHA
    pins = {name: row['sha256'] for name, row in plan['modules'].items()}
    extension.validate_plan(plan)
    need(len(plan['order']) == len(plan['modules']) == len(pins) == plan['module_count'] == 694, 'wrong closure size')
    changed = [name for name in plan['order'] if plan['modules'][name] != prior_plan['modules'][name]]
    need(changed == [REPAIRED], 'unexpected changed row')
    restored = copy.deepcopy(plan)
    restored['modules'][REPAIRED]['sha256'] = BEFORE_SHA
    need(restored == prior_plan, 'non-hash plan delta')
    edges = sum(len(row['imports']) for row in plan['modules'].values())
    need(edges == old['import_edges'] == 6675, 'wrong import count')
    source_delta = {
        'schema': 'persistent_string_promotion694_v3_explicit_argument_delta_v1',
        'old_plan_sha256': sha(CLOUD / 'persistent-string-promotion-linux-dependencies-v2.json'),
        'old_pins_sha256': sha(CLOUD / 'persistent-string-promotion-linux-source-pins-v2.json'),
        'changed_module': REPAIRED, 'before_sha256': BEFORE_SHA, 'after_sha256': AFTER_SHA,
        'old_source_snapshot': str(historical_path), 'new_source': str(current_path),
        'repair_record_sha256': sha(CLOUD / 'name-persistent-fresh-argument-repair-v1.json'),
        'old_proof_step': old_step.decode(), 'new_proof_step': new_step.decode(),
        'single_exact_proof_step_replace_reproduces_current_bytes': True,
        'all_other_source_bytes_and_all694_imports_order_targets_equal': True,
        'helper_source': str(helpers), 'helper_source_sha256': sha(helpers),
        'proof_argument_evidence': 'n_at_new_absent has no w in its conclusion; the explicit application supplies v, and n_fresh_at_new supplies the premise with original persistent tier and capacity. nPersistentFresh is definitionally nFreshHandle(nPers st)v(HW0).',
        'analogous_existing_source': str(analogous), 'analogous_existing_source_sha256': sha(analogous),
        'all_declarations_statements_imports_and_assumptions_text_unchanged': True,
        'actual_repaired_compilation_or_kernel_check_performed': False,
        'failed_generation_manifest_reference_only_not_read': repair['failed_generation_manifest'],
        'historical855_and861_F5_plans_not_modified': True,
        'proof_acceptance': False, 'full_port_complete': False,
    }
    before = {}
    for name in plan['order']:
        row = plan['modules'][name]
        path = (ROOT / row['path']).resolve(strict=True)
        need(path.is_relative_to(ROOT / 'rocq') or path.is_relative_to(ROOT / 'verification/x64/generated')
             or (path.is_relative_to(GENERATED) and path.suffix == '.v'), 'unexpected current source path')
        need(sha(path) == row['sha256'] and deps.imports(path) == row['imports'], 'current source/import changed')
        before[str(path)] = row['sha256']
    need(deps.plan(plan['targets'], extra_roots=[GENERATED]) == plan, 'current complete source topology changed')

    # Reviewed metadata alone: all583 source/object chains, the complete old
    # selected577 inventory, and old independently reviewed imports. Identical
    # source bytes plus the old select_reuse review witness the import bridge.
    origin_review = read(CLOUD / 'evidence/partial583-independent-v1/actual-review-v1.json')
    origin_rows = origin_review['all_source_object_copy_compilation_chains']
    need(origin_review['source_modules'] == len(origin_rows) == 583, 'wrong reviewed origin scope')
    need(origin_review['certificate_sha256'] == old['partial_certificate_sha256'], 'wrong original certificate')
    addendum = read(CLOUD / 'name-physical-reflag-launch-v2-original-anchor-addendum-v1.json')
    need(addendum['new1154_entry_origin_inventory_equal_to_old'] and addendum['old_inventory_bound_to_old_independent_manifest'], 'original inventory not independently anchored')
    original_inventory = read(CLOUD / 'evidence/name-physical-reflag-launch-source-v2/verified-origin-source-object-hashes.json')
    need(len(original_inventory) == 1154, 'wrong historical byte inventory size')
    origin_candidates, excluded, inventory_expected = {}, {}, {}
    for name, row in origin_rows.items():
        if name not in plan['modules']:
            excluded[name] = 'absent_from694_source_closure'
            continue
        need(row['source_sha256'] == pins[name], 'reviewed original source no longer matches')
        need(name in prior_plan['modules'] and name in old['source_topology_reuse_candidates'], 'missing reviewed import bridge')
        origin_candidates[name] = {'source_sha256': row['source_sha256'], 'object_sha256': row['object_sha256'],
                                   'imports': prior_plan['modules'][name]['imports']}
        for suffix, key in (('.v', 'source_sha256'), ('.vo', 'object_sha256')):
            inventory_expected[str(ORIGIN / (name + suffix))] = row[key]
    need(inventory_expected == original_inventory, 'metadata inventory differs from original reviewed inventory')
    reused = extension.select_reuse(origin_candidates, plan)
    recomputed = set()
    for name in plan['order']:
        if name in origin_candidates and set(plan['modules'][name]['imports']) <= recomputed:
            recomputed.add(name)
    fresh = [name for name in plan['order'] if name not in reused]
    need(reused == recomputed == set(origin_candidates) == set(old['source_topology_reuse_candidates']), 'reuse closure mismatch')
    need(len(reused) == 577 and len(fresh) == 117 and len(excluded) == 6, 'wrong derived reuse/fresh counts')
    need(fresh == old['fresh_compile_in_order'], 'prior117 fresh order changed')
    need(REPAIRED in fresh and REPAIRED not in reused, 'repaired source must compile fresh')

    argv = copy.deepcopy(old['command_argv'])
    for flag, value in (('--plan', PLAN), ('--source-pins', PINS), ('--build', BUILD)):
        argv[argv.index(flag) + 1] = str(value)
    parsed = reviewer.parse_launch_argv(argv, True)
    main_ast = next(node for node in ast.parse(DRIVER.read_text()).body if isinstance(node, ast.FunctionDef) and node.name == 'main')
    parser_nodes = []
    for node in main_ast.body:
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'args' for t in node.targets):
            break
        parser_nodes.append(node)
    namespace = {'argparse': argparse, 'Path': Path, '__doc__': driver.__doc__}
    exec(compile(ast.Module(body=parser_nodes, type_ignores=[]), '<frozen-producer-argparse-only>', 'exec'), namespace)
    args = namespace['parser'].parse_args(argv[2:])
    request = {key: str(value) if isinstance(value, Path) else [str(p) for p in value] if isinstance(value, list) else value
               for key, value in vars(args).items()}
    request['resource_contract'] = driver.resource_contract()
    need(request == parsed and all(type(request[key]) is float for key in reviewer.NUMERIC), 'producer/reviewer parser mismatch')
    normalized = copy.deepcopy(request)
    for key in ('plan', 'source_pins', 'build'):
        normalized[key] = old['outer_request_expected'][key]
    need(normalized == old['outer_request_expected'], 'unexpected literal launch request delta')
    need(driver.PROFILE == {'compile_seconds': 300, 'compile_rss_gib': 4, 'audit_seconds': 3600, 'audit_rss_gib': 4, 'reserve_gib': 7}, 'fixed profile changed')
    need(request['resource_contract'] == old['resource_contract'], 'resource contract or old exact-source exceptions changed')
    policies = {name: {'source_sha256': pins[name], 'policy': driver.compile_policy(name, pins[name])} for name in fresh}
    old_policies = read(ROOT / old['fresh_compile_policy']['per_source_schedule'])
    policy_delta = [name for name in fresh if policies[name] != old_policies[name]]
    need(policy_delta == [REPAIRED], 'unexpected policy schedule delta')
    normalized_policies = copy.deepcopy(policies)
    normalized_policies[REPAIRED]['source_sha256'] = BEFORE_SHA
    need(normalized_policies == old_policies, 'resource policy changed with explicit proof argument')
    baseline = driver.runner_policy(300, 4 * linux_job.GIB)
    exceptional = {name: row for name, row in policies.items() if row['policy'] != baseline}
    need(set(exceptional) == {'AguaLTypedNameStringInternPush', 'AguaLTypedNameStringInternSlices', 'AguaLTypedNameStringInternModel'}, 'unexpected policy exceptions')
    need(all(row['policy'] == driver.runner_policy(45, linux_job.GIB) for row in exceptional.values()), 'exception policy changed')
    python_which = shutil.which('python3')
    need(python_which is not None, 'python3 unavailable')
    python_path = Path(python_which).resolve(strict=True)
    python = {'command_token': 'python3', 'which_path': python_which, 'resolved_path': str(python_path), 'sha256': sha(python_path)}
    need(python == old['python'], 'literal interpreter identity changed')

    DEST.mkdir(exist_ok=False)
    write(PLAN, plan)
    write(PINS, pins)
    write(DEST / 'source-delta.json', source_delta)
    with (DEST / 'proof-before.v').open('xb') as handle:
        handle.write(old_bytes)
    with (DEST / 'proof-after.v').open('xb') as handle:
        handle.write(new_bytes)
    proof_diff = ''.join(difflib.unified_diff(old_bytes.decode().splitlines(keepends=True),
        new_bytes.decode().splitlines(keepends=True), fromfile='historical/n_persistent_fresh_absent.v',
        tofile='successor/n_persistent_fresh_absent.v'))
    with (DEST / 'proof.diff').open('x') as handle:
        handle.write(proof_diff)
    write(DEST / 'expected-request.json', request)
    write(DEST / 'current-source-hashes-before.json', before)
    write(DEST / 'reviewed-controls-before.json', controls)
    write(DEST / 'fresh-source-compile-policies.json', policies)
    reuse = {
        'schema': 'persistent_string_promotion_source_only_original583_reuse_derivation_v3',
        'reviewed_origin_metadata': str(CLOUD / 'evidence/partial583-independent-v1/actual-review-v1.json'),
        'reviewed_origin_metadata_sha256': sha(CLOUD / 'evidence/partial583-independent-v1/actual-review-v1.json'),
        'original_anchor_addendum_sha256': sha(CLOUD / 'name-physical-reflag-launch-v2-original-anchor-addendum-v1.json'),
        'original_partial583_certificate_sha256': old['partial_certificate_sha256'],
        'historical_external_anchors_not_read': external_anchors,
        'original_reviewed_modules': 583, 'source_matching_candidates': len(origin_candidates),
        'excluded_original_modules': excluded, 'origin_candidate_metadata': origin_candidates,
        'import_provenance': 'Each candidate is in the original independently reviewed577 reuse set. Its source hash and old694 import row are unchanged in694v3; the old selected closure and original source/object inventory are bound by the independent b1026 anchor addendum. No current origin-info, certificate, object or source artifact was read.',
        'frozen_select_reuse_and_separate_topological_recomputation_equal': True,
        'reuse_in_new_topological_order': [name for name in plan['order'] if name in reused],
        'fresh_compile_in_order': fresh, 'source_topology_reuse_candidates': sorted(reused),
        'original1154_entry_inventory_exactly_equal': True,
        'actual_origin_receipt_chain_replayed': False, 'current_original_artifact_bytes_rehashed': False,
        'failed628_or694_object_or_archive_blob_read': False, 'failed_extension_reuse_authorized': False,
        'proof_acceptance': False, 'full_port_complete': False,
    }
    write(DEST / 'original583-reuse-derivation.json', reuse)
    after = {path: sha(path) for path in before}
    after_controls = {path: sha(path) for path in controls}
    need(before == after and controls == after_controls, 'bound source/control bytes changed during preparation')
    write(DEST / 'current-source-hashes-after.json', after)
    write(DEST / 'reviewed-controls-after.json', after_controls)
    need(shutil.which('python3') == python_which and Path(python_which).resolve(strict=True) == python_path
         and sha(python_path) == python['sha256'], 'interpreter changed during preparation')
    candidate = {
        'schema': 'persistent_string_promotion_partial583_launch_candidate_v3',
        'status': 'source_only694_v3_explicit_argument_successor_pending_independent_and_root_launch_review',
        'recorded_utc': datetime.now(timezone.utc).isoformat(),
        'cwd': str(ROOT), 'command_argv': argv, 'python': python,
        'launcher_environment': old['launcher_environment'], 'driver_sha256': sha(DRIVER),
        'partial_certificate_sha256': old['partial_certificate_sha256'], 'origin_info_sha256': old['origin_info_sha256'],
        'origin_scope': old['origin_scope'], 'original_partial583_independent_review_sha256': old['original_partial583_independent_review_sha256'],
        'plan_sha256': sha(PLAN), 'source_pins_sha256': sha(PINS), 'targets': plan['targets'],
        'source_modules': 694, 'import_edges': edges, 'expected_reuse': len(reused), 'expected_compile': len(fresh),
        'expected_recursive_kernel_modules': 694, 'source_topology_reuse_candidates': sorted(reused),
        'fresh_compile_in_order': fresh, 'resource_contract': request['resource_contract'],
        'fresh_compile_policy': {'baseline_modules': 114, 'baseline': baseline,
            'exact_source_exception_modules': 3, 'exceptions': exceptional,
            'per_source_schedule': str((DEST / 'fresh-source-compile-policies.json').relative_to(ROOT)),
            'per_source_schedule_sha256': sha(DEST / 'fresh-source-compile-policies.json')},
        'kernel_policy': request['resource_contract']['recursive_kernel_policy'],
        'outer_request_expected': request,
        'outer_request_expected_file': str((DEST / 'expected-request.json').relative_to(ROOT)),
        'outer_request_expected_sha256': sha(DEST / 'expected-request.json'),
        'outer_request_serialization': old['outer_request_serialization'],
        'reviewed_controls_sha256': controls,
        'historical_original_anchors_not_reopened': external_anchors,
        'reuse_derivation': {'path': str((DEST / 'original583-reuse-derivation.json').relative_to(ROOT)),
                            'sha256': sha(DEST / 'original583-reuse-derivation.json')},
        'preparation_script_sha256': sha(__file__),
        'source_delta_from694v2': {'path': str((DEST / 'source-delta.json').relative_to(ROOT)),
            'sha256': sha(DEST / 'source-delta.json'), 'only_changed_module': REPAIRED,
            'historical_plan_and_source_packets_preserved': True},
        'queue_proposal': {'root_only_serial_assignment': True,
            'supersedes_failed694v2_after_independent_and_root_review': True,
            'preserved694v2_candidate_path': str(OLD), 'preserved694v2_candidate_sha256': sha(OLD),
            'candidate_does_not_assign_or_acquire_serial_slot': True,
            'fresh_destination': str(BUILD), 'destination_absence_not_inspected_in_source_only_preparation': True},
        'preparation_checks': {'all694_current_sources_and_complete_import_graph_checked': True,
            'before_after_source_and_control_hashes_equal': True,
            'original583_metadata_derives577_reuse_and117_fresh': True,
            'frozen_reviewer_and_producer_argparse_match_with_exact_float_types': True,
            'unchanged_complete_resource_contract_including_exceptions': True,
            'current_origin_build_prefix_artifact_reads': False, 'coqdep_compiler_kernel_or_native_executed': False,
            'actual_origin_receipt_chain_replayed': False, 'future_build_path_created_or_inspected': False},
        'prelaunch_requirements': [
            'Independent launch-candidate review and root launch review are required; source review alone is not execution approval.',
            'Only root can assign the serial slot and approve the separately pinned outer launcher for this new v3 packet; historical launchers/queues are not changed here.',
            'Root must recheck every pinned control/source, exact original partial583 certificate, absent fresh build path, and live resource admission.',
            'Recheck literal python3 PATH resolution, resolved interpreter and SHA; reject COQPATH/ROCQPATH/OCAMLPARAM/OCAMLRUNPARAM overrides.',
            'The frozen0e producer must replay its complete original partial583 certificate/runtime/receipt verifier before reuse. Metadata-only preparation is not a current artifact verification.',
            'After execution, bind actual result, identity and request; require the exact expected request bytes/hash,577 original copies,114 baseline fresh compiles and3 exact-source exception compiles, both dependency passes and the whole694 recursive kernel.',
            'No source, object or result from failed628v1, failed694v1, failed694v2 or any failed/completed extension is a reusable origin; all117 non-original modules compile fresh.',
            'Final independent actual evidence review and correspondence review remain required; recursive promoteN, physical scratch reset, native and full-port claims remain open.',
        ],
        'proof_tools_executed': False, 'proof_lock_acquired': False, 'actual_job_started': False,
        'execution_authorization': False, 'ready': False, 'proof_acceptance': False, 'full_port_complete': False,
    }
    write(CANDIDATE, candidate)
    files = [Path(__file__), SCOPE, PLAN, PINS, CANDIDATE, *sorted(path for path in DEST.rglob('*') if path.is_file())]
    manifest = {'schema': 'persistent_string_promotion_launch_source_freeze_v3',
        'files': {str(path.relative_to(ROOT)): sha(path) for path in files},
        'source_plan_sha256': sha(PLAN), 'source_pins_sha256': sha(PINS),
        'source_modules': 694, 'expected_reuse': 577, 'expected_compile': 117,
        'proof_tools_executed': False, 'proof_lock_acquired': False, 'execution_authorization': False,
        'proof_acceptance': False, 'full_port_complete': False}
    write(DEST / 'manifest.json', manifest)
    for path in [Path(__file__), SCOPE, PLAN, PINS, CANDIDATE, *[path for path in DEST.rglob('*') if path.is_file()]]:
        path.chmod(0o444)
    for directory in (DEST, CLOUD):
        fd = os.open(directory, os.O_RDONLY | os.O_DIRECTORY)
        try:
            os.fsync(fd)
        finally:
            os.close(fd)
    print(json.dumps({'candidate_sha256': sha(CANDIDATE), 'plan_sha256': sha(PLAN), 'pins_sha256': sha(PINS), 'source_delta_sha256': sha(DEST / 'source-delta.json'), 'expected_request_sha256': sha(DEST / 'expected-request.json'),
        'manifest_sha256': sha(DEST / 'manifest.json'), 'reuse_derivation_sha256': sha(DEST / 'original583-reuse-derivation.json'),
        'source_modules': 694, 'expected_reuse': 577, 'expected_compile': 117,
        'fresh_baseline4GiB300s': 114, 'fresh_existing_exact_source1GiB45s': 3,
        'proof_tools_executed': False, 'full_port_complete': False}, indent=2))


if __name__ == '__main__':
    main()
