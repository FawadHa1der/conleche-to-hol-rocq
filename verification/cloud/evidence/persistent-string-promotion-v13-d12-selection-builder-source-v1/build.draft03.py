"""Pure held D12 source composition; no filesystem, process, or payload API.

Static output waits for actual MAT9 source reviews. Driver output additionally
waits for actual three-output planner reviews. Returned buffers are held only.
"""
import ast
import copy
import hashlib
import json
import math
import re
from pathlib import PurePosixPath

R = '/workspace/conleche-to-hol-rocq'
C = R + '/verification/cloud'
E = C + '/evidence'
D = E + '/persistent-string-promotion-boundary-selection-v12-draft'
DESTINATIONS = {
    'proposal': E + '/persistent-string-promotion-v13-root-path-proposal-v3/paths.json',
    'template': D + '/configuration.pending.json',
    'planner': D + '/assembler-source-v1/planner.draft01.py',
    'driver': D + '/selection-resolution-source-v1/resolve.draft01.py',
}
FIXED = {'old_declaration': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v11-draft/source-resolution-observation-v1/declaration.json', 'sha256': '3b38cf56142243822c0c69c8bcf7fc1a60e842eaa32f983c32b208f4d22e8447'}, 'old_driver': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v11-draft/selection-resolution-source-v1/resolve.draft04.py', 'sha256': '780033058be9a5faf693717368a776219128c70451ef03b721004fde85845c0d'}, 'old_planner': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v11-draft/assembler-source-v1/planner.draft04.py', 'sha256': '0c95c3390961da7f48e3a834e537045e5857fa5d5e60218e5d4d471ba5cf7194'}, 'old_proposal': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v13-root-path-proposal-v2/paths.json', 'sha256': '55b15c2509667ad54756b9e52658a78af765204175220d85989c4dcbb7e06028'}, 'old_resolved': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v11-draft/source-resolution-observation-v1/configuration.resolved.json', 'sha256': '1d47ddd19af8d8aacbdc5465e6a2eed2797fe0e27140be6a7218f1d43e75fa46'}, 'old_template': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v11-draft/configuration.pending.json', 'sha256': 'de5e71e94ab02069aefc9642f0f11cbe37ea40c416f358431ac830fe10e9a865'}}
ACTIVE = {'combined_source_peer': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-recovery-independent-source-review-v14.json', 'sha256': '84dd7a0aa52e34116c5b3ada20ca52965c02149d2119d04c96521a8dd1086010'}, 'combined_source_root': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-recovery-root-source-review-v14.json', 'sha256': '016f45ba49d0d52f9a37f38be1aec2abfd306eefe80a3af11d7546b9be7a1540'}, 'materializer': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-builder-source-v9/materialize_boundary.py', 'sha256': '3f5ca42afef8c951f974ffbde208ed73bb4eb373c67ea71aadbacfd4854dce2c'}, 'source_plan': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-launcher-candidate-v14.json', 'sha256': '8365799324f6517e3495a0dd5edd6cea7bbd27a7ba22c31b77daf5fe976751f6'}}
PATH_CHOICE = {'path': E + '/persistent-string-promotion-v13-d12-path-choice-root-v1/selection.json', 'sha256': '3d8ee4174e33dcb3a1884f21f30921a69f25f9f5ab90f7944ba84105bc5eab3c'}
ACTIVE_ROLES = ('source_plan', 'combined_source_root', 'combined_source_peer', 'materializer', 'materializer_root', 'materializer_peer')
MAP_ROLES = ('combined_source_root', 'combined_source_peer', 'materializer_root', 'materializer_peer')
OLD_PENDING_ALIASES = ('selection_assembler_source', 'selection_assembler_source_peer', 'selection_assembler_source_root', 'role_specific_pre_selection_static_contract')
REVIEW_SLOTS = ('downstream_component_peer', 'downstream_component_root', 'selection_assembler_source_peer', 'selection_assembler_source_root')
PARAM_KEYS = {'schema', 'materializer_root', 'materializer_peer', 'materializer_root_map_count', 'materializer_peer_map_count', 'root_path_choice', 'planner_source_root', 'planner_source_peer', 'execution_authorization', 'proof_acceptance', 'full_port_complete'}
MAX_LEAF = 32 * 2**20
MAX_TOTAL = 128 * 2**20

def need(value, message):
    if not value:
        raise ValueError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def path(value):
    need(type(value) is str and value.startswith(C + '/') and len(value) <= 4096 and '\x00' not in value and '\\' not in value and str(PurePosixPath(value)) == value and '..' not in PurePosixPath(value).parts, 'canonical cloud metadata path')
    return value

def descriptor(value):
    need(type(value) is dict and set(value) == {'path', 'sha256'}, 'closed descriptor')
    path(value['path'])
    need(type(value['sha256']) is str and re.fullmatch('[0-9a-f]{64}', value['sha256']) is not None, 'complete SHA256')
    return value

def pairs(items):
    out = {}
    for key, value in items:
        need(key not in out, 'unique JSON keys')
        out[key] = value
    return out

def finite(value):
    result = float(value)
    need(math.isfinite(result), 'finite JSON number')
    return result

def decode(raw):
    return json.loads(raw, object_pairs_hook=pairs, parse_float=finite, parse_constant=lambda _: need(False, 'finite JSON constant'))

def encode(value):
    return (json.dumps(value, ensure_ascii=True, sort_keys=True, separators=(',', ':'), allow_nan=False) + '\n').encode()

def ref(p, raw):
    return {'path': path(p), 'sha256': digest(raw)}

def same(a, b):
    if type(a) is not type(b):
        return False
    if type(a) is dict:
        return a.keys() == b.keys() and all(same(a[k], b[k]) for k in a)
    if type(a) is list:
        return len(a) == len(b) and all(same(x, y) for x, y in zip(a, b))
    return a == b

class Memory:
    def __init__(self, supplied):
        need(type(supplied) is dict and all(type(p) is str and type(b) is bytes and len(b) <= MAX_LEAF for p, b in supplied.items()), 'bounded immutable metadata buffers')
        need(sum(map(len, supplied.values())) <= MAX_TOTAL, 'bounded metadata total')
        self.supplied = supplied
        self.checked = {}

    def raw(self, value):
        descriptor(value)
        p, h = value['path'], value['sha256']
        need(p in self.supplied and digest(self.supplied[p]) == h, 'exact supplied metadata SHA256: ' + p)
        need(p not in self.checked or self.checked[p] == h, 'conflicting source descriptor')
        self.checked[p] = h
        return self.supplied[p]

    def doc(self, value):
        return decode(self.raw(value))

def clearance(record, pass_field='source_review_passed', root=False):
    need(type(record) is dict and record.get(pass_field) is True and record.get('blocking_findings', []) == [], 'passed source review')
    need(all(record.get(k) is False for k in ('proof_acceptance', 'full_port_complete')), 'no proof or full authority')
    need(record.get('execution_authorization', False) is False, 'no execution authority')
    if root:
        need(record.get('issuer') == 'root', 'root source issuer')
    out = record.get('checked_files')
    need(type(out) is dict, 'finite checked map')
    for p, h in out.items():
        # Runtime source maps may name project sources outside cloud metadata.
        need(type(p) is str and 1 < len(p) <= 4096 and p.startswith('/') and str(PurePosixPath(p)) == p and '..' not in PurePosixPath(p).parts and '\x00' not in p and '\\' not in p, 'canonical absolute source path')
        need(type(h) is str and re.fullmatch('[0-9a-f]{64}', h) is not None, 'complete checked-map SHA256')
    return out

def assignment_value(raw, name):
    nodes = [n for n in ast.parse(raw).body if isinstance(n, ast.Assign) and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name) and n.targets[0].id == name]
    need(len(nodes) == 1, 'unique module assignment ' + name)
    return ast.literal_eval(nodes[0].value)

def replace_assignments(raw, replacements):
    text = raw.decode('utf-8')
    lines = text.splitlines(keepends=True)
    changes = []
    for name, expression in replacements.items():
        nodes = [n for n in ast.parse(text).body if isinstance(n, ast.Assign) and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name) and n.targets[0].id == name]
        need(len(nodes) == 1 and nodes[0].lineno == nodes[0].end_lineno, 'one-line module assignment ' + name)
        node = nodes[0]
        need(lines[node.lineno - 1].startswith(name + '='), 'exact baseline assignment prefix')
        changes.append((node.lineno - 1, name + '=' + expression + '\n'))
    for i, line in changes:
        lines[i] = line
    result = ''.join(lines).encode()
    # All bytes outside the selected assignment lines remain byte-identical.
    original = text.splitlines(keepends=True)
    selected = {i for i, _ in changes}
    need(all(original[i] == lines[i] for i in range(len(lines)) if i not in selected), 'all other source bytes conserved')
    a, b = ast.parse(raw), ast.parse(result)
    for tree in (a, b):
        tree.body = [n for n in tree.body if not (isinstance(n, ast.Assign) and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name) and n.targets[0].id in replacements)]
    need(ast.dump(a, include_attributes=False) == ast.dump(b, include_attributes=False), 'all other source AST conserved')
    return result

def merge(pins, addition):
    need(type(addition) is dict, 'explicit finite map')
    for p, h in addition.items():
        need(p not in pins or pins[p] == h, 'selected path/hash conflict: ' + p)
        pins[p] = h

def baseline(m):
    template = m.doc(FIXED['old_template'])
    resolved = m.doc(FIXED['old_resolved'])
    old = m.doc(FIXED['old_declaration'])
    need(set(template) == set(resolved) and all(same(template[k], resolved[k]) for k in template if k != 'pending_pre_selection_descriptors'), 'exact old configuration resolution')
    need(len(template['known_source_anchors']) == 36 and len(template['explicit_source_map_closures']) == 10 and len(template['pending_pre_selection_descriptors']) == 6, 'exact old36/10/6')
    need(all(v is None for v in template['pending_pre_selection_descriptors'].values()), 'old unresolved template')
    need(type(old['file_count']) is int and old['file_count'] == 15721 and len(old['input_refs']) == 15721, 'old exact15721 declaration')
    need(old['physical_bytes'] is None and old['full_port_complete'] is False and old['proof_acceptance'] is False, 'old declaration supplies no census or acceptance')
    return template, resolved, old

def row(role, value, count):
    return {'role': role, 'descriptor': copy.deepcopy(value), 'declared_count': count, 'field': 'checked_files', 'required_pass_field': 'source_review_passed'}

def validate_parameters(parameters):
    need(type(parameters) is dict and set(parameters) == PARAM_KEYS, 'closed D12 composition parameters')
    need(parameters['schema'] == 'promotion_v13_D12_selection_builder_parameters_v1', 'parameter schema')
    need(all(parameters[k] is False for k in ('execution_authorization', 'proof_acceptance', 'full_port_complete')), 'no parameter authority')
    need(same(parameters['root_path_choice'], PATH_CHOICE), 'actual root path choice required')
    for role in ('materializer_root', 'materializer_peer'):
        descriptor(parameters[role])
        need(type(parameters[role + '_map_count']) is int and parameters[role + '_map_count'] > 0, 'actual MAT source-map count required')

def review_paths(refs, protected, paths):
    selected = [descriptor(value)['path'] for value in refs]
    need(len(set(selected)) == len(selected), 'distinct review role paths')
    future = {p for group in paths.values() for p in group.values()}
    directories = {paths[group][key] for group, key in (('capture', 'ATTEMPT'), ('capture', 'DEST'), ('boundary', 'HERE'), ('boundary', 'OUT'), ('writer', 'ATTEMPT'), ('writer', 'DEST'))}
    directories.update(str(PurePosixPath(paths[group]['SELF']).parent) for group in paths)
    excluded = set(protected) | set(DESTINATIONS.values()) | future | directories | {v['path'] for v in FIXED.values()} | {PATH_CHOICE['path']}
    need(not (set(selected) & excluded), 'review path distinct from selected sources and outputs')
    need(not any(p.startswith(d + '/') for p in selected for d in directories), 'review path outside future output directories')
    need(not any(p.startswith(D + '/source-resolution-observation-') for p in selected), 'review path outside source-resolution outputs')

def static_packet(parameters, authenticated_metadata):
    """Return three held bytes buffers after concrete source review parameters."""
    validate_parameters(parameters)
    m = Memory(authenticated_metadata)
    template, old_resolved, old = baseline(m)
    proposal = m.doc(FIXED['old_proposal'])
    choice = m.doc(PATH_CHOICE)
    need(choice['issuer'] == 'root' and choice['source_only_path_choice'] is True and same(choice['baseline_proposal'], FIXED['old_proposal']), 'root selected path recipe')
    need(choice['chosen_proposal_path'] == DESTINATIONS['proposal'] and choice['chosen_selection_directory'] == D, 'exact root destinations')
    need(all(choice[k] is False for k in ('canonical_proposal_written', 'path_absence_or_reservation_observed', 'execution_authorization', 'proof_acceptance', 'full_port_complete', 'runtime_admission')), 'root choice carries no runtime observation')
    need(same(choice['paths']['boundary'], proposal['paths']['boundary']) and same(choice['paths']['writer'], proposal['paths']['writer']), 'boundary/writer paths conserved')
    changed = {k for k in proposal['paths']['capture'] if choice['paths']['capture'][k] != proposal['paths']['capture'][k]}
    need(changed == set(choice['changed_capture_roles']) == {'ATTEMPT', 'BINDING', 'REQUEST', 'RUNNER_REVIEW', 'SELF'}, 'five capture paths only')
    proposal = copy.deepcopy(proposal)
    proposal['paths'] = copy.deepcopy(choice['paths'])
    proposal_raw = encode(proposal)
    proposal_ref = ref(DESTINATIONS['proposal'], proposal_raw)
    current = copy.deepcopy(ACTIVE)
    current.update({k: copy.deepcopy(parameters[k]) for k in ('materializer_root', 'materializer_peer')})
    review_paths([current['materializer_root'], current['materializer_peer']], set(old['input_refs']) | {value['path'] for value in ACTIVE.values()}, proposal['paths'])
    for value in current.values():
        m.raw(value)
    source = current['materializer']
    mat_sources = assignment_value(m.raw(source), 'SOURCES')
    required_mat = {source['path']: source['sha256']}
    need(type(mat_sources) is dict and len(mat_sources) == 27, 'conserved27 MAT source roles')
    for value in mat_sources.values():
        need(type(value) is tuple and len(value) == 2, 'MAT source tuple')
        merge(required_mat, {value[0]: value[1]})
    need(len(required_mat) == 28, 'distinct MAT self plus27')
    mat_root, mat_peer = m.doc(current['materializer_root']), m.doc(current['materializer_peer'])
    need(same(mat_root.get('independent_source_review'), current['materializer_peer']), 'actual MAT root/peer join')
    for role, record in [('materializer_root', mat_root), ('materializer_peer', mat_peer)]:
        checked = clearance(record, root=role.endswith('_root'))
        need(len(checked) == parameters[role + '_map_count'] and all(checked.get(p) == h for p, h in required_mat.items()), 'complete actual MAT source map')
    need(mat_root['checked_files'].get(current['materializer_peer']['path']) == current['materializer_peer']['sha256'], 'root checks actual MAT peer')
    known = copy.deepcopy(template['known_source_anchors'])
    for role in ACTIVE_ROLES:
        known['retained_D11_' + role] = known[role]
        known[role] = current[role]
    known['retained_D11_root_paths_proposal'] = known['root_paths_proposal']
    known['root_paths_proposal'] = proposal_ref
    for role in OLD_PENDING_ALIASES:
        known['retained_D11_' + role] = copy.deepcopy(old_resolved['pending_pre_selection_descriptors'][role])
    known['retained_D11_selection_contract'] = copy.deepcopy(FIXED['old_template'])
    maps = copy.deepcopy(template['explicit_source_map_closures'])
    for item in maps:
        if item['role'] in MAP_ROLES:
            item['role'] = 'retained_D11_' + item['role']
    for role in MAP_ROLES:
        checked = clearance(m.doc(current[role]), root=role.endswith('_root'))
        count = {'combined_source_root': 901, 'combined_source_peer': 900}.get(role, parameters.get(role + '_map_count'))
        need(len(checked) == count, 'current exact shallow map count')
        maps.append(row(role, current[role], count))
    for role in ('selection_assembler_source_peer', 'selection_assembler_source_root'):
        alias = 'retained_D11_' + role
        maps.append(row(alias, known[alias], len(clearance(m.doc(known[alias]), root=role.endswith('_root')))))
    result = copy.deepcopy(template)
    result['known_source_anchors'], result['explicit_source_map_closures'] = known, maps
    need(len(known) == 48 and len(maps) == 16 and len(result['pending_pre_selection_descriptors']) == 6 and all(v is None for v in result['pending_pre_selection_descriptors'].values()), 'exact48/16/6')
    template_raw = encode(result)
    template_ref = ref(DESTINATIONS['template'], template_raw)
    planner_raw = replace_assignments(m.raw(FIXED['old_planner']), {'TEMPLATE': repr(template_ref)})
    planner_ref = ref(DESTINATIONS['planner'], planner_raw)
    # Offline subset proof uses only selected maps, not any selected leaf bytes.
    carrier = {}
    base = m.doc(known['base_projection'])['physical_input_refs']
    merge(carrier, base)
    merge(carrier, {v['path']: v['sha256'] for v in known.values()})
    for item in maps:
        need(item['descriptor'] == known[item['role']], 'named explicit map descriptor')
        checked = clearance(m.doc(item['descriptor']), item['required_pass_field'])
        need(len(checked) == item['declared_count'], 'retained exact shallow map count')
        merge(carrier, checked)
    for role in ('downstream_component_peer', 'downstream_component_root'):
        value = old_resolved['pending_pre_selection_descriptors'][role]
        merge(carrier, {value['path']: value['sha256']})
        merge(carrier, clearance(m.doc(value), root=role.endswith('_root')))
    need(all(carrier.get(p) == h for p, h in old['input_refs'].items()), 'every old15721 pair retained before stat')
    offline = {v['path'] for v in FIXED.values()} | {PATH_CHOICE['path']}
    offline_only = offline - set(old['input_refs'])
    need(not (offline_only & set(carrier)), 'offline producer metadata not selected')
    policy = m.doc(known['policy'])
    logical = set(policy['G7']['selected_logical_obligations']) | set(policy['whole_representations'])
    future = {p for group in proposal['paths'].values() for p in group.values()}
    directories = {proposal['paths'][group][key] for group, key in (('capture', 'ATTEMPT'), ('capture', 'DEST'), ('boundary', 'HERE'), ('boundary', 'OUT'), ('writer', 'ATTEMPT'), ('writer', 'DEST'))}
    directories.update(str(PurePosixPath(proposal['paths'][group]['SELF']).parent) for group in proposal['paths'])
    need(not ((logical | future | directories) & set(carrier)) and not any(p.startswith(d + '/') for d in directories for p in carrier), 'no logical or later paths in static carrier')
    need(len(carrier) + 1 < 16384, 'static carrier reserves history and pending growth')
    files = {DESTINATIONS['proposal']: proposal_raw, DESTINATIONS['template']: template_raw, DESTINATIONS['planner']: planner_raw}
    return {'held_files': files, 'descriptors': {'proposal': proposal_ref, 'template': template_ref, 'planner': planner_ref}, 'audit': {'schema': 'promotion_v13_D12_held_static_composition_v1', 'offline_source_metadata': dict(sorted(m.checked.items())), 'retained_old_pair_count': 15721, 'known_anchor_count': 48, 'shallow_map_count': 16, 'pending_descriptor_count': 6, 'static_carrier_count_not_final_SC': len(carrier), 'old_declaration_selected': False, 'actual_final_SC_count': None, 'actual_final_SC_bytes': None, 'canonical_outputs_written': False, 'payload_read_or_stat': False, 'runtime_admission': False, 'proof_acceptance': False, 'full_port_complete': False}}

def driver_packet(parameters, authenticated_metadata):
    """Compose driver only after actual peer/root reviews of the static packet."""
    packet = static_packet(parameters, authenticated_metadata)
    peer_ref = descriptor(parameters['planner_source_peer'])
    root_ref = descriptor(parameters['planner_source_root'])
    m = Memory(authenticated_metadata)
    configuration = decode(packet['held_files'][DESTINATIONS['template']])
    proposal = decode(packet['held_files'][DESTINATIONS['proposal']])
    protected = set(m.doc(FIXED['old_declaration'])['input_refs'])
    protected.update(value['path'] for value in configuration['known_source_anchors'].values())
    for item in configuration['explicit_source_map_closures']:
        protected.update(clearance(m.doc(item['descriptor']), item['required_pass_field']))
    review_paths([peer_ref, root_ref], protected, proposal['paths'])
    peer, root = m.doc(peer_ref), m.doc(root_ref)
    required = {v['path']: v['sha256'] for v in packet['descriptors'].values()}
    need(clearance(peer) == required, 'planner peer exact three-output runtime map')
    need(clearance(root, root=True) == {**required, peer_ref['path']: peer_ref['sha256']}, 'planner root exact four-output runtime map')
    need(same(root.get('independent_source_review'), peer_ref), 'actual planner root/peer join')
    for p, raw in packet['held_files'].items():
        need(m.raw(ref(p, raw)) == raw, 'actual canonical static source bytes')
    old_resolved = m.doc(FIXED['old_resolved'])
    fixed = {k: copy.deepcopy(old_resolved['pending_pre_selection_descriptors'][k]) for k in ('downstream_component_peer', 'downstream_component_root')}
    fixed.update({'selection_assembler_source': packet['descriptors']['planner'], 'selection_assembler_source_peer': peer_ref, 'selection_assembler_source_root': root_ref})
    raw = replace_assignments(m.raw(FIXED['old_driver']), {'D': "C/'evidence/persistent-string-promotion-boundary-selection-v12-draft'", 'TEMPLATE': repr(packet['descriptors']['template']), 'FIXED': repr(fixed)})
    return {'held_files': {DESTINATIONS['driver']: raw}, 'descriptor': ref(DESTINATIONS['driver'], raw), 'audit': {'schema': 'promotion_v13_D12_held_driver_composition_v1', 'offline_source_metadata': dict(sorted(m.checked.items())), 'static_descriptors': packet['descriptors'], 'only_replaced_assignments': ['D', 'TEMPLATE', 'FIXED'], 'all_other_driver_bytes_conserved': True, 'actual_source_stat_census_performed': False, 'actual_final_SC_count': None, 'actual_final_SC_bytes': None, 'canonical_outputs_written': False, 'runtime_admission': False, 'proof_acceptance': False, 'full_port_complete': False}}
