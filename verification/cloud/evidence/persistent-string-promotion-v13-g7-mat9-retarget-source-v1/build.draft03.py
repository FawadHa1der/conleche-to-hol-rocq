"""Pure staged MAT8-to-MAT9 source retarget; no I/O or operational execution."""
import ast
import copy
import datetime
import hashlib
import json
import math
import re

C = '/workspace/conleche-to-hol-rocq/verification/cloud'
E = C + '/evidence'
G = E + '/persistent-string-promotion-v13-g7-anchor-key-repair-source-v1'
Q = E + '/persistent-string-promotion-v13-g7-coherent-route-source-v2'
A = E + '/persistent-string-promotion-v13-combined-map-sufficiency-source-audit-v1'
TARGET = E + '/persistent-string-promotion-boundary-builder-source-v9/materialize_boundary.py'
ROOT_PATH = C + '/persistent-string-promotion-recovery-root-source-review-v14.json'
PEER_PATH = C + '/persistent-string-promotion-recovery-independent-source-review-v14.json'
INVENTORY_PATH = E + '/persistent-string-promotion-v14-combined-peer-held-v1/source-hash-inventory.json'
FIXED = {
    'materializer': {'path': E + '/persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py', 'sha256': '5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71'},
    'helper': {'path': E + '/persistent-string-promotion-recovery-gate-source-v14/recovery_operational_v14.py', 'sha256': 'ce4f8d19603a8aebec602285b1224641dd70be29910693455839c80b878005bd'},
    'plan': {'path': C + '/persistent-string-promotion-launcher-candidate-v14.json', 'sha256': '8365799324f6517e3495a0dd5edd6cea7bbd27a7ba22c31b77daf5fe976751f6'},
    'outer': {'path': E + '/launch-persistent-string-promotion-actual-v14.py', 'sha256': 'b61b1c16a8798b08b13b4a09b18a9213125b347bc7e9124016c651045303483f'},
    'guard': {'path': E + '/run-persistent-string-promotion-guard-v14.py', 'sha256': 'd9288a54217e0493e74eff9fb9ee9c27ec4c5fa0d141c1913ac8476afaf8e68e'},
    'generation': {'path': E + '/persistent-string-promotion-v13-g7-coherent-route-root-v1/generation.json', 'sha256': 'b9db2f3829c68602b3b97d4b02b131392dadbaadedbeb57ca334917fa1316a98'},
    'concrete_peer': {'path': Q + '/concrete-independent-v1/review.json', 'sha256': '9ced6f60f200f3cca5d1087e20486f1c7f05235c80adc2054a0d8cede8206a5e'},
    'map_audit': {'path': A + '/review.json', 'sha256': '6766757f8285a1826653c50490bf70303af98db76796656009dc1b1a709648d4'},
}
PROVENANCE = {
    'conditional_map_audit': FIXED['map_audit'],
    'conditional_map_audit_manifest': {'path': A + '/manifest.json', 'sha256': 'b2aae31440c66a2626d523f4ea5c55d426c7279aa274a5c4647041ceb1f40022'},
    'conditional_map_audit_freeze': {'path': A + '/freeze.json', 'sha256': '560774001d4f43f5204c2a9a9de4ae77095f36a43bb0cf3cfcf1697a748b3f78'},
    'canonical_source_generation': FIXED['generation'],
    'canonical_source_review': FIXED['concrete_peer'],
    'canonical_source_review_manifest': {'path': Q + '/concrete-independent-v1/source-manifest.json', 'sha256': '48a86889162d310a55642e88858ae8fa4c09d88f391e14ec7cde0a561d715892'},
    'canonical_source_review_freeze': {'path': Q + '/concrete-independent-v1/freeze.json', 'sha256': '175335daaf601f0106758bce1ec87bfb8cda07d36b1c2622a0cb5702d9f63880'},
    'inherited_combined_root_review': {'path': C + '/persistent-string-promotion-recovery-root-source-review-v13.json', 'sha256': '19a88b4ded215981b4eee45bab3c9187152f3fd0599ea607ccb02b261fd0552c'},
    'inherited_combined_peer_review': {'path': C + '/persistent-string-promotion-recovery-independent-source-review-v13.json', 'sha256': '6ab1a790d8219fcca4ccd64e9f76ee81f61186f8b50266230a8ba7753fe35968'},
    'repair_source_candidate': {'path': G + '/recovery_operational_v13.candidate.py', 'sha256': 'ce4f8d19603a8aebec602285b1224641dd70be29910693455839c80b878005bd'},
    'repair_source_manifest': {'path': G + '/source-manifest.json', 'sha256': 'a97111bc8821f427470de9ea5d15200f82cad7bce4e76b5771c6a1f2435af9ea'},
    'repair_source_freeze': {'path': G + '/freeze.json', 'sha256': '00835e3ba3a5390e5f70790c322d06e197bc9bd000dd35dcc36b7ec3c582697e'},
    'repair_independent_review': {'path': G + '/independent-v1/final-review.json', 'sha256': 'e734e2940f527868b561deec0ca7973b4f1e2a0091092e9e7d102d8cc3c75a9f'},
    'repair_root_review': {'path': C + '/persistent-string-promotion-v13-g7-anchor-key-repair-root-source-review-v1.json', 'sha256': '90fabf589cdeb5f728e1e65e56de567bd38590885d3a4278206901217cd1f5a8'},
    'component_recipe': {'path': Q + '/independent-v1/combined-runtime-component-recipe-v2.json', 'sha256': 'd51de2af17eb9a62bddbf4f1fafdf34000a73ba18f1d9bc03d8aac2acac17d4d'},
}
ROOT_FIELDS = set('schema issuer recorded_utc source_review_passed blocking_findings checked_files independent_source_review execution_authorization proof_acceptance full_port_complete'.split())
PEER_FIELDS = set('schema reviewer recorded_utc source_review_passed blocking_findings checked_files scope offline_source_review_provenance execution_authorization runtime_admission proof_acceptance full_port_complete'.split())
PEER_SCOPE = {'MAT9_finalized_or_reviewed': False, 'actual_current_capture_performed': False, 'all_old15721_physical_selection_pairs_must_remain': True, 'canonical_peer_or_root_placed_by_this_review': False, 'checked_map_role': 'Exactly900 known source/control pins, excluding this peer and the future root; root adds this actual peer digest to form901.', 'current694_source_bytes_authenticated': True, 'final_U_or_phase_budget_fit_established': False, 'final_boundary_source_clearance_map_is_separate': True, 'full_historical_and_representation_obligations_unchanged': True, 'new_repair_provenance_five_stay_offline': True, 'old378_extra_pairs_retained_in_old_SC_declaration': True, 'original583_and577reuse117fresh_obligations_unchanged': True, 'physical_SC_capture_or_current_identity_or_absence_authority': False, 'proof_binary_or_archive_read': False, 'review': 'Combined concrete source composition and exact conserved-reader map membership only; inherited reviews plus reviewed one-literal repair and actual four-source placement.', 'runtime_or_proof_sources_executed': False, 'separate_historical_map_counts': [30, 61, 986], 'separate_post_capture_map_counts': [41, 45], 'source_file_count_authenticated': 900}
INVENTORY_REF = {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v14-combined-peer-held-v1/source-hash-inventory.json', 'sha256': '899fcf1c94d13b94b0682beba3b1c362020abe012bba698b15f1506386903ce4'}
ROLES = ('helper', 'plan', 'outer', 'guard', 'source_root', 'source_peer')
LEAF_CAP = 16 * 2**20
TOTAL_METADATA_CAP = 32 * 2**20

def need(value, message):
    if not value:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def same(a, b):
    if type(a) is not type(b): return False
    if type(a) is dict: return a.keys() == b.keys() and all(same(a[k], b[k]) for k in a)
    if type(a) in (list, tuple): return len(a) == len(b) and all(same(x, y) for x, y in zip(a, b))
    return a == b

def ref(value, path=None):
    need(type(value) is dict and set(value) == {'path', 'sha256'}, 'resolved closed source descriptor')
    p, h = value['path'], value['sha256']
    need(type(p) is str and p.startswith(C + '/') and '\\' not in p and '\x00' not in p
         and all(part not in ('', '.', '..') for part in p.split('/')[1:]), 'canonical task metadata path')
    need(path is None or p == path, 'exact current role path')
    need(type(h) is str and re.fullmatch('[0-9a-f]{64}', h) is not None, 'actual complete SHA256 required')
    return value

def strict(raw):
    need(type(raw) is bytes and len(raw) <= LEAF_CAP, 'bounded immutable JSON bytes')
    def pairs(items):
        result = {}
        for k, v in items:
            need(k not in result, 'duplicate JSON key')
            result[k] = v
        return result
    def constant(_): raise ValueError('nonfinite JSON constant')
    def floating(token):
        value = float(token); need(math.isfinite(value), 'nonfinite JSON number'); return value
    try: value = json.loads(raw.decode('utf-8'), object_pairs_hook=pairs, parse_constant=constant, parse_float=floating)
    except (UnicodeError, json.JSONDecodeError, RecursionError) as exc: raise ValueError('invalid strict JSON') from exc
    need(type(value) is dict, 'closed object record required')
    return value

def false(record, names=('execution_authorization', 'proof_acceptance', 'full_port_complete')):
    need(all(record.get(name) is False for name in names), 'record widens source/runtime/proof authority')

def pending_parameters():
    return {'schema': 'promotion_v13_g7_mat9_source_parameters_v1', 'source_only': True,
            'source_root': None, 'source_peer': None, 'execution_authorization': False,
            'runtime_admission': False, 'proof_acceptance': False, 'full_port_complete': False}

def parameters(value):
    need(type(value) is dict and set(value) == set(pending_parameters()), 'closed staged parameter fields')
    need(value['schema'] == pending_parameters()['schema'] and value['source_only'] is True, 'source-only parameter schema')
    false(value, ('execution_authorization', 'runtime_admission', 'proof_acceptance', 'full_port_complete'))
    ref(value['source_root'], ROOT_PATH); ref(value['source_peer'], PEER_PATH)
    return copy.deepcopy(value)

def assignment(tree, name):
    nodes = [n for n in tree.body if isinstance(n, ast.Assign) and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name) and n.targets[0].id == name]
    need(len(nodes) == 1, 'exact single assignment ' + name)
    return nodes[0]

def _metadata(buffers, params):
    refs = {**FIXED, 'source_root': params['source_root'], 'source_peer': params['source_peer']}
    pins = {value['path']: value['sha256'] for value in refs.values()}
    need(type(buffers) is dict and len(pins) == 10 and set(buffers) == set(pins), 'exact ten finite supplied metadata buffers')
    total = 0
    for path, digest in pins.items():
        raw = buffers[path]
        need(type(raw) is bytes and len(raw) <= LEAF_CAP, 'bounded immutable metadata leaf')
        total += len(raw)
        need(total <= TOTAL_METADATA_CAP and sha(raw) == digest, 'supplied metadata hash/aggregate bound')
    return {name: buffers[value['path']] for name, value in refs.items()}

def _known(raw):
    generation, concrete, audit = (strict(raw[name]) for name in ('generation', 'concrete_peer', 'map_audit'))
    expected_outputs = {FIXED[name]['path']: {**FIXED[name], 'bytes': len(raw[name])} for name in ('helper', 'plan', 'outer', 'guard')}
    expected_pins = {path: value['sha256'] for path, value in expected_outputs.items()}
    need(generation['schema'] == 'promotion_v13_g7_coherent_route_actual_source_generation_v1' and generation['issuer'] == 'root'
         and same(generation['actual_outputs'], expected_outputs) and generation['actual_source_files_written'] == 4
         and generation['actual_source_bytes_written'] == 751528, 'actual four canonical source generation joins')
    false(generation, ('execution_authorization', 'runtime_admission', 'proof_acceptance', 'full_port_complete', 'output_source_modules_compiled_or_executed', 'full_capture_or_provider_or_proof_executed'))
    need(concrete['schema'] == 'promotion_v13_g7_concrete_route_placement_independent_review_v1'
         and concrete['source_placement_review_passed'] is True and concrete['blocking_findings'] == []
         and same(concrete['checked_files'], expected_pins)
         and same(concrete['source_generation'], {**FIXED['generation'], 'bytes': len(raw['generation'])})
         and concrete['all_actual_held_and_rederived_bytes_equal'] is True, 'exact independent concrete four-source review')
    false(concrete, ('execution_authorization', 'runtime_admission', 'proof_acceptance', 'full_port_complete', 'actual_target_writes_by_this_review', 'canonical_source_clearance_issued', 'combined_source_sufficiency_passed', 'future_combined_clearance_issued'))
    need(audit['schema'] == 'promotion_v13_combined_map_concrete_reader_sufficiency_source_audit_v1'
         and audit['audit_passed'] is True and audit['blocking_findings'] == []
         and same(audit['additional_pairs_required_in_new_combined_map_by_audited_readers'], {})
         and audit['conditional_combined_map_count'] == 901
         and audit['current694']['exact_pair_count'] == 694
         and audit['current694']['all_present_in_plan893_component901_oldroot1278_oldpeer1276_SC15721'] is True,
         'authenticated conditional source-map sufficiency audit')
    false(audit, ('execution_authorization', 'runtime_admission', 'proof_acceptance', 'full_port_complete', 'fresh_combined_source_review_issued', 'new_materializer_source_or_reviews_issued'))

def _maps(raw, params, sources):
    plan = strict(raw['plan'])
    need(plan['schema'] == 'persistent_string_promotion_recovery_source_plan_v13'
         and plan['source_root_review_path'] == ROOT_PATH and same(plan['modules']['recovery'], FIXED['helper']), 'active plan/source role joins')
    false(plan, ('ready', 'execution_authorization', 'compiler_launch_authorized', 'proof_acceptance', 'full_port_complete'))
    need(type(plan['source_inputs']) is dict and len(plan['source_inputs']) == 893, 'exact893 explicit active source inputs')
    expected = dict(plan['source_inputs'])
    def add(path, digest):
        need(path not in expected or expected[path] == digest, 'conflicting required runtime source pin')
        expected[path] = digest
    for name in ('plan', 'guard', 'outer', 'source_peer', 'prepared_context', 'prepared_context_root', 'prepared_context_peer'):
        path, digest = sources[name]; add(path, digest)
    helpers = ast.literal_eval(assignment(ast.parse(raw['guard']), 'HELPERS').value)
    need(type(helpers) is dict and set(helpers) == {'hol_remaining100_snapshot_v2', 'linux_job'}, 'exact guard support-helper roles')
    for name, digest in helpers.items(): add(C + '/' + name + '.py', digest)
    need(len(expected) == 901 and expected.get(PEER_PATH) == params['source_peer']['sha256'], 'exact901 combined-root reader map with actual peer')
    peer_expected = dict(expected); peer_expected.pop(PEER_PATH)
    need(len(peer_expected) == 900, 'exact900 peer map without self')
    offline_paths = {PROVENANCE[name]['path'] for name in ('repair_source_candidate', 'repair_source_manifest', 'repair_source_freeze', 'repair_independent_review', 'repair_root_review')}
    need(not (set(expected) & (offline_paths | {ROOT_PATH, TARGET})), 'no offline evidence reintroduction or self/dependent MAT9 cycle')
    return expected, peer_expected

def _clearances(raw, params, root_expected, peer_expected):
    root, peer = strict(raw['source_root']), strict(raw['source_peer'])
    need(set(root) == ROOT_FIELDS and root['schema'] == 'persistent_string_promotion_recovery_root_source_review_v13'
         and root['issuer'] == 'root' and root['source_review_passed'] is True and root['blocking_findings'] == []
         and same(root['independent_source_review'], params['source_peer'])
         and same(root['checked_files'], root_expected), 'exact closed10 current root clearance/map/join')
    false(root)
    need(set(peer) == PEER_FIELDS and peer['schema'] == 'persistent_string_promotion_recovery_independent_source_review_v13'
         and type(peer['reviewer']) is str and 0 < len(peer['reviewer']) <= 256
         and same(peer['scope'], PEER_SCOPE)
         and peer['source_review_passed'] is True and peer['blocking_findings'] == []
         and same(peer['checked_files'], peer_expected), 'exact closed12 current peer clearance/map')
    false(peer, ('execution_authorization', 'runtime_admission', 'proof_acceptance', 'full_port_complete'))
    def stamp(value):
        need(type(value) is str and 0 < len(value) <= 128, 'explicit source-review timestamp')
        try: parsed = datetime.datetime.fromisoformat(value.replace('Z', '+00:00'))
        except ValueError as exc: raise ValueError('invalid source-review timestamp') from exc
        need(parsed.tzinfo is not None and parsed.utcoffset() == datetime.timedelta(0), 'zero-offset UTC source-review timestamp')
        return parsed
    need(stamp(strict(raw['generation'])['finished_utc']) <= stamp(peer['recorded_utc']) <= stamp(root['recorded_utc']), 'actual placement then peer then root review chronology')
    provenance = peer['offline_source_review_provenance']
    need(type(provenance) is dict and set(provenance) == set(PROVENANCE) | {'bounded_source_hash_inventory'}, 'exact16 offline provenance roles')
    for name, expected in PROVENANCE.items():
        ref(provenance[name]); need(same(provenance[name], expected), 'exact actual offline provenance ' + name)
    ref(provenance['bounded_source_hash_inventory'], INVENTORY_PATH)
    need(same(provenance['bounded_source_hash_inventory'], INVENTORY_REF), 'exact observed bounded source inventory descriptor')
    return root, peer

def _retarget(original, old_sources, sources):
    need(len(original) == 62250, 'exact MAT8 source length')
    spans = []
    for name in ROLES:
        for old, new in zip(old_sources[name], sources[name]):
            a, b = old.encode('ascii'), new.encode('ascii')
            need(original.count(a) == 1, 'unique original role descriptor literal ' + name)
            start = original.index(a); spans.append((start, start + len(a), b))
    spans.sort(); need(len(spans) == 12 and all(spans[i][1] <= spans[i + 1][0] for i in range(11)), 'twelve disjoint descriptor literal spans')
    parts, previous = [], 0
    for start, end, replacement in spans:
        parts.extend((original[previous:start], replacement)); previous = end
    parts.append(original[previous:]); result = b''.join(parts)
    before, after = ast.parse(original), ast.parse(result)
    expected = copy.deepcopy(before)
    assignment(expected, 'SOURCES').value = ast.parse(repr(sources), mode='eval').body
    need(ast.dump(expected, include_attributes=False) == ast.dump(after, include_attributes=False), 'all module AST outside six source descriptors conserved')
    need(same(ast.literal_eval(assignment(after, 'SOURCES').value), sources), 'exact27 final source roles')
    old_text, new_text = original.decode('ascii'), result.decode('ascii')
    old_defs = [n for n in before.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))]
    new_defs = [n for n in after.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))]
    need(len(old_defs) == len(new_defs) and all(ast.get_source_segment(old_text, a) == ast.get_source_segment(new_text, b) for a, b in zip(old_defs, new_defs)), 'all MAT functions/classes byte-identical')
    return result, len(old_defs)

def build(buffers, supplied_parameters):
    params = parameters(supplied_parameters)
    raw = _metadata(buffers, params); _known(raw)
    old_sources = ast.literal_eval(assignment(ast.parse(raw['materializer']), 'SOURCES').value)
    need(type(old_sources) is dict and len(old_sources) == 27 and all(name in old_sources for name in ROLES), 'exact27 original MAT source roles')
    sources = copy.deepcopy(old_sources)
    for name in ROLES:
        value = params[name] if name in ('source_root', 'source_peer') else FIXED[name]
        sources[name] = (value['path'], value['sha256'])
    expected_root, expected_peer = _maps(raw, params, sources)
    root, peer = _clearances(raw, params, expected_root, expected_peer)
    output, unchanged_definitions = _retarget(raw['materializer'], old_sources, sources)
    return {'files': {TARGET: output}, 'report': {
        'schema': 'promotion_v13_g7_mat9_pure_source_derivation_v1',
        'candidate': {'path': TARGET, 'sha256': sha(output), 'bytes': len(output)},
        'baseline': dict(FIXED['materializer']), 'changed_roles': list(ROLES),
        'unchanged_source_role_count': 21, 'unchanged_function_class_count': unchanged_definitions,
        'all_other_source_bytes_unchanged': True, 'all_other_module_AST_unchanged': True,
        'source_root': dict(params['source_root']), 'source_peer': dict(params['source_peer']),
        'root_runtime_checked_file_count': len(expected_root), 'peer_runtime_checked_file_count': len(expected_peer),
        'offline_peer_provenance_descriptors': copy.deepcopy(peer['offline_source_review_provenance']),
        'offline_provenance_recursively_selected': False, 'bounded_source_hash_inventory_replayed': False,
        'supplied_metadata': {key: {'sha256': sha(value), 'bytes': len(value)} for key, value in buffers.items()},
        'actual_MAT9_placement': None, 'MAT9_source_root_review': None, 'MAT9_source_peer_review': None,
        'proposed_target_observed_absent_or_reserved': False, 'materializer_or_provider_executed': False,
        'history_or_full_capture_validated': False, 'final_physical_selection_or_memory_admitted': False,
        'source_only': True, 'execution_authorization': False, 'runtime_admission': False,
        'proof_acceptance': False, 'full_port_complete': False,
    }}
