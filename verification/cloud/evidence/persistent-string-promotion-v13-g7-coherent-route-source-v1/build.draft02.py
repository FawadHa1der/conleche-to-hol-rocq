"""Pure, finite transformation of four held V13 recovery-route source files.

No filesystem/process/provider interface. Caller supplies exactly nine bounded
authenticated metadata buffers; returned bytes are proposals for later root
placement, not observations of the proposed paths or runtime clearance.
"""
import ast
import copy
import hashlib
import json
import math
import re

C = '/workspace/conleche-to-hol-rocq/verification/cloud'
E = C + '/evidence'
G = E + '/persistent-string-promotion-v13-g7-anchor-key-repair-source-v1'
FIXED = {
    'old_helper': {'path': E + '/persistent-string-promotion-recovery-gate-source-v13/recovery_operational_v13.py', 'sha256': 'e9c7341963134cadde79b32db7d5b793f3361e2fae1c294004fe6cdbad8db588'},
    'old_plan': {'path': C + '/persistent-string-promotion-launcher-candidate-v13.json', 'sha256': '0b5b53e90042105894db501fe680c4f648dcb22995915644aafa3b655182e498'},
    'old_outer': {'path': E + '/launch-persistent-string-promotion-actual-v13.py', 'sha256': 'ae8e2d2d2c0b3c24b97c331fddda7179f664b712fc6a6111a2d39663a5d0f330'},
    'old_guard': {'path': E + '/run-persistent-string-promotion-guard-v13.py', 'sha256': '582b357bbee221320917326624de9dd4eefdd2319884935e653c819343e589f1'},
    'helper': {'path': G + '/recovery_operational_v13.candidate.py', 'sha256': 'ce4f8d19603a8aebec602285b1224641dd70be29910693455839c80b878005bd'},
    'helper_manifest': {'path': G + '/source-manifest.json', 'sha256': 'a97111bc8821f427470de9ea5d15200f82cad7bce4e76b5771c6a1f2435af9ea'},
    'helper_freeze': {'path': G + '/freeze.json', 'sha256': '00835e3ba3a5390e5f70790c322d06e197bc9bd000dd35dcc36b7ec3c582697e'},
    'helper_peer': {'path': G + '/independent-v1/final-review.json', 'sha256': 'e734e2940f527868b561deec0ca7973b4f1e2a0091092e9e7d102d8cc3c75a9f'},
    'held_helper_root': {'path': C + '/persistent-string-promotion-v13-g7-anchor-key-repair-root-source-review-v1.json', 'sha256': '90fabf589cdeb5f728e1e65e56de567bd38590885d3a4278206901217cd1f5a8'},
}
TARGETS = {
    'helper': E + '/persistent-string-promotion-recovery-gate-source-v14/recovery_operational_v14.py',
    'plan': C + '/persistent-string-promotion-launcher-candidate-v14.json',
    'outer': E + '/launch-persistent-string-promotion-actual-v14.py',
    'guard': E + '/run-persistent-string-promotion-guard-v14.py',
}
FUTURE_COMBINED_ROOT = C + '/persistent-string-promotion-recovery-root-source-review-v14.json'
FUTURE_COMBINED_PEER = C + '/persistent-string-promotion-recovery-independent-source-review-v14.json'
CONTEXT_HELPER_KEYS = ('helper', 'helper_manifest', 'helper_freeze', 'helper_peer')
CONTEXT_PROVIDER_KEYS = ('provider_freeze', 'provider_manifest', 'provider_peer')
LEAF_CAP = 16 * 2**20
METADATA_CAP = 32 * 2**20


def need(value, message):
    if not value:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def same(a, b):
    if type(a) is not type(b):
        return False
    if type(a) is dict:
        return a.keys() == b.keys() and all(same(a[key], b[key]) for key in a)
    if type(a) in (tuple, list):
        return len(a) == len(b) and all(same(x, y) for x, y in zip(a, b))
    return a == b


def strict_json(raw):
    need(type(raw) is bytes and len(raw) <= LEAF_CAP, 'bounded exact JSON bytes')
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, 'duplicate JSON key')
            result[key] = value
        return result
    def constant(_):
        raise ValueError('nonfinite JSON constant')
    def floating(token):
        value = float(token)
        need(math.isfinite(value), 'nonfinite JSON number')
        return value
    try:
        result = json.loads(raw.decode('utf-8'), object_pairs_hook=pairs, parse_constant=constant, parse_float=floating)
    except (UnicodeError, json.JSONDecodeError, RecursionError) as exc:
        raise ValueError('invalid strict JSON') from exc
    need(type(result) is dict, 'JSON object required')
    return result


def encode(value):
    return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()


def descriptor(value):
    need(type(value) is dict and set(value) == {'path', 'sha256'}, 'closed descriptor')
    path, sha = value['path'], value['sha256']
    need(type(path) is str and path.startswith(C + '/') and '\x00' not in path and '\\' not in path
         and all(part not in ('', '.', '..') for part in path.split('/')[1:]), 'canonical task metadata path')
    need(type(sha) is str and re.fullmatch('[0-9a-f]{64}', sha) is not None, 'exact SHA256')
    return value


def _load(metadata):
    pins = {row['path']: row['sha256'] for row in FIXED.values()}
    need(type(metadata) is dict and set(metadata) == set(pins) and len(pins) == 9, 'exact nine supplied metadata buffers')
    total = 0
    for path, sha in pins.items():
        raw = metadata[path]
        need(type(raw) is bytes and len(raw) <= LEAF_CAP, 'bounded supplied bytes')
        total += len(raw)
        need(total <= METADATA_CAP and digest(raw) == sha, 'exact fixed metadata hash and total bound')
    return {name: metadata[ref['path']] for name, ref in FIXED.items()}


def _false(doc, names):
    need(all(name in doc and doc[name] is False for name in names), 'source evidence cannot widen authority')


def _validate_helper_context(docs):
    manifest, freeze, peer, root = (docs[name] for name in ('helper_manifest', 'helper_freeze', 'helper_peer', 'held_helper_root'))
    candidate = {**FIXED['helper'], 'bytes': 208248}
    original = {**FIXED['old_helper'], 'bytes': 208248}
    need(manifest['schema'] == 'promotion_v13_g7_anchor_key_repair_source_manifest_v1' and manifest['source_only'] is True
         and same(manifest['candidate'], candidate) and same(manifest['source'], original), 'exact held repair manifest')
    need(freeze['schema'] == 'promotion_v13_g7_anchor_key_repair_source_freeze_v1' and freeze['source_only'] is True
         and same(freeze['candidate'], candidate) and same(freeze['source_manifest'], FIXED['helper_manifest']), 'exact held repair freeze')
    need(peer['schema'] == 'promotion_v13_g7_anchor_key_final_candidate_independent_review_v1'
         and peer['candidate_source_review_passed'] is True and peer['entire_candidate_bytes_match_independent_prediction'] is True
         and same(peer['candidate'], candidate) and peer['blocking_findings'] == [], 'exact candidate independent source review')
    need(root['schema'] == 'promotion_v13_g7_anchor_key_repair_root_source_review_v1'
         and root['issuer'] == 'root' and root['source_review_passed'] is True and root['blocking_findings'] == []
         and same(root['held_candidate'], candidate) and same(root['source'], original)
         and same(root['independent_review'], FIXED['helper_peer'])
         and root['all_other_source_bytes_conserved'] is True, 'exact held-only root source review')
    for record in (manifest, freeze, peer, root):
        _false(record, ('execution_authorization', 'proof_acceptance', 'full_port_complete'))
    _false(peer, ('runtime_admission', 'canonical_source_executed', 'provider_or_runtime_or_proof_executed', 'actual_target_writes'))
    _false(root, ('runtime_admission', 'canonical_source_modified', 'combined_runtime_source_clearance_reissued', 'dependent_source_pins_retargeted'))
    for record in (manifest, peer, root):
        pins = record['checked_files']
        need(type(pins) is dict and pins.get(FIXED['helper']['path']) == FIXED['helper']['sha256']
             and pins.get(FIXED['old_helper']['path']) == FIXED['old_helper']['sha256'], 'held source checks bind exact before/after bytes')
    need(root['checked_files'].get(FIXED['helper_peer']['path']) == FIXED['helper_peer']['sha256'], 'root binds exact final held peer')


def _assignment_nodes(tree, name):
    nodes = [node for node in tree.body if isinstance(node, ast.Assign) and len(node.targets) == 1
             and isinstance(node.targets[0], ast.Name) and node.targets[0].id == name]
    need(len(nodes) == 1, 'exact single top-level assignment: ' + name)
    return nodes[0]


def _replace_rhs(raw, replacements):
    """Change only explicitly named assignment RHS bytes, preserving the rest."""
    need(type(raw) is bytes, 'exact source bytes')
    text = raw.decode('ascii')
    before = ast.parse(text)
    lines = text.splitlines(keepends=True)
    starts = [0]
    for line in lines:
        starts.append(starts[-1] + len(line))
    spans = []
    for name, rhs in replacements.items():
        value = _assignment_nodes(before, name).value
        replacement = ast.parse(rhs, mode='eval').body
        spans.append((starts[value.lineno - 1] + value.col_offset,
                      starts[value.end_lineno - 1] + value.end_col_offset, rhs, name, replacement))
    spans.sort()
    need(all(spans[i][1] <= spans[i + 1][0] for i in range(len(spans) - 1)), 'non-overlapping assignment RHS ranges')
    pieces, previous = [], 0
    for start, end, rhs, _, _ in spans:
        pieces.extend((text[previous:start], rhs))
        previous = end
    pieces.append(text[previous:])
    rendered = ''.join(pieces)
    after = ast.parse(rendered)
    expected = copy.deepcopy(before)
    for _, _, _, name, replacement in spans:
        _assignment_nodes(expected, name).value = replacement
    need(ast.dump(expected, include_attributes=False) == ast.dump(after, include_attributes=False), 'all other module AST conserved')
    original_defs = [node for node in before.body if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))]
    final_defs = [node for node in after.body if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))]
    need(len(original_defs) == len(final_defs) and all(ast.get_source_segment(text, old) == ast.get_source_segment(rendered, new)
         for old, new in zip(original_defs, final_defs)), 'every existing function/class source byte conserved')
    return rendered.encode('ascii'), {'changed_assignment_rhs': sorted(replacements), 'unchanged_function_class_count': len(original_defs),
        'all_bytes_outside_named_rhs_unchanged': True, 'all_other_module_ast_unchanged': True}


def _plan(old_plan, helper_ref):
    need(old_plan['schema'] == 'persistent_string_promotion_recovery_source_plan_v13'
         and old_plan['source_root_review_schema'] == 'persistent_string_promotion_recovery_root_source_review_v13', 'preserved V13 plan/review schemas')
    _false(old_plan, ('ready', 'execution_authorization', 'compiler_launch_authorized', 'proof_acceptance', 'full_port_complete'))
    need(type(old_plan['actual_anchors']) is dict and len(old_plan['actual_anchors']) == 18
         and all(value is None for value in old_plan['actual_anchors'].values()), 'eighteen actual anchor slots remain null')
    need(same(old_plan['modules']['recovery'], FIXED['old_helper']), 'old active helper exact')
    old_inputs = old_plan['source_inputs']
    need(type(old_inputs) is dict and len(old_inputs) == 892, 'exact original explicit source map')
    for path, sha in old_inputs.items():
        descriptor({'path': path, 'sha256': sha}) if path.startswith(C + '/') else need(type(path) is str and path.startswith(('/workspace/.proof-native/', '/workspace/conleche-to-hol-rocq/rocq/')) and '\x00' not in path and '\\' not in path and all(part not in ('', '.', '..') for part in path.split('/')[1:]) and type(sha) is str and re.fullmatch('[0-9a-f]{64}', sha) is not None, 'fixed historical proof source pin')
    context = old_plan['historical_representation']['source_clearance_context']
    need(type(context) is dict and set(context) == set(CONTEXT_HELPER_KEYS + CONTEXT_PROVIDER_KEYS), 'exact descriptive helper/provider context')
    need(context['helper']['sha256'] == FIXED['old_helper']['sha256'], 'old descriptive held helper identity')
    result = copy.deepcopy(old_plan)
    result['modules']['recovery'] = dict(descriptor(helper_ref))
    result['source_root_review_path'] = FUTURE_COMBINED_ROOT
    for name in CONTEXT_HELPER_KEYS:
        result['historical_representation']['source_clearance_context'][name] = dict(FIXED[name])
    added = {helper_ref['path']: helper_ref['sha256']}
    for name in CONTEXT_HELPER_KEYS + ('held_helper_root',):
        ref = FIXED[name]
        need(ref['path'] not in added, 'distinct new explicit helper/control paths')
        added[ref['path']] = ref['sha256']
    need(len(added) == 6 and not (set(added) & set(old_inputs)), 'six fresh additive source obligations')
    forbidden = {TARGETS[name] for name in ('plan', 'outer', 'guard')} | {FUTURE_COMBINED_ROOT, FUTURE_COMBINED_PEER}
    need(not (set(old_inputs) | set(added)) & forbidden, 'no self or dependent source/review map cycle')
    result['source_inputs'].update(added)
    need(len(result['source_inputs']) == 898 and all(result['source_inputs'].get(path) == sha for path, sha in old_inputs.items()), 'all original892 source pins retained exactly')
    return result, added


def build(metadata):
    """Return four immutable held byte buffers; root placement remains pending."""
    raw = _load(metadata)
    docs = {name: strict_json(raw[name]) for name in ('old_plan', 'helper_manifest', 'helper_freeze', 'helper_peer', 'held_helper_root')}
    _validate_helper_context(docs)
    old, repaired = raw['old_helper'], raw['helper']
    bad, good = b"V13_G7_ANCHORS['source_root']", b"V13_G7_ANCHORS['root_source']"
    need(len(old) == len(repaired) == 208248 and old.count(bad) == 1 and old.replace(bad, good) == repaired,
         'exact already-reviewed one-key helper repair')
    need(raw['old_plan'] == encode(docs['old_plan']), 'preserve exact existing sorted two-space JSON encoding')
    helper_ref = {'path': TARGETS['helper'], 'sha256': digest(repaired)}
    plan, added = _plan(docs['old_plan'], helper_ref)
    plan_bytes = encode(plan)
    plan_sha = digest(plan_bytes)
    outer, outer_report = _replace_rhs(raw['old_outer'], {
        'V7_PLAN': "CLOUD/'persistent-string-promotion-launcher-candidate-v14.json'",
        'V7_PLAN_SHA': repr(plan_sha),
    })
    modules = ast.literal_eval(_assignment_nodes(ast.parse(raw['old_guard']), 'V7_MODULES').value)
    need(same(modules, docs['old_plan']['modules']), 'old guard and plan modules agree exactly')
    modules['recovery'] = helper_ref
    guard, guard_report = _replace_rhs(raw['old_guard'], {
        'V7_PLAN': "CLOUD/'persistent-string-promotion-launcher-candidate-v14.json'",
        'V7_PLAN_SHA': repr(plan_sha),
        'V7_OUTER': "CLOUD/'evidence/launch-persistent-string-promotion-actual-v14.py'",
        'V7_OUTER_SHA': repr(digest(outer)),
        'V7_REVIEW': "CLOUD/'persistent-string-promotion-recovery-root-source-review-v14.json'",
        'V7_MODULES': repr(modules),
    })
    need(same(modules, plan['modules']), 'held active plan and guard modules coherent')
    files = {TARGETS['helper']: repaired, TARGETS['plan']: plan_bytes, TARGETS['outer']: outer, TARGETS['guard']: guard}
    reports = {
        'schema': 'promotion_v13_g7_coherent_held_route_derivation_v1',
        'predicted_output_content': {name: {'path': path, 'sha256': digest(files[path]), 'bytes': len(files[path])} for name, path in TARGETS.items()},
        'supplied_metadata': {FIXED[name]['path']: {'sha256': FIXED[name]['sha256'], 'bytes': len(value)} for name, value in raw.items()},
        'helper_one_key_change_only': True, 'outer_conservation': outer_report, 'guard_conservation': guard_report,
        'old_source_input_count': 892, 'new_source_input_count': 898, 'added_explicit_source_pins': added,
        'all_old_source_inputs_preserved': True,
        'changed_plan_top_level_fields': ['historical_representation', 'modules', 'source_inputs', 'source_root_review_path'],
        'context_scope': 'Descriptive provenance authenticated inside plan; actual readers use explicit source_inputs. No context checked-map recursion is implied.',
        'new_helper_context': plan['historical_representation']['source_clearance_context'],
        'held_candidate_root': dict(FIXED['held_helper_root']),
        'actual_target_placement_record': None,
        'canonical_helper_source_clearance': None,
        'future_combined_root': {'path': FUTURE_COMBINED_ROOT, 'sha256': None},
        'future_combined_peer': {'path': FUTURE_COMBINED_PEER, 'sha256': None},
        'future_materializer_source_and_reviews': None,
        'proposed_paths_observed_absent_or_reserved': False,
        'future_combined_or_runtime_clearance_issued': False,
        'provider_or_source_module_executed': False,
        'source_only': True, 'execution_authorization': False, 'runtime_admission': False,
        'proof_acceptance': False, 'full_port_complete': False,
    }
    return {'files': files, 'report': reports}
