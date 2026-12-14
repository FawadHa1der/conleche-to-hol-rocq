"""Independent source-only review. Fictional authority/declaration stay in memory.

Reads a finite set of historical source metadata, never selected payload leaves.
Executes only the selected pure validator and its pure dependency helpers.
"""
import ast
import copy
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).parent
O = HERE.parent
SOURCE = O / 'build.draft03.py'
PIN = '087c1d68b99a85766c0a03f0abae0d74f4e6f92575b2f3df120d132851fd9903'
read_pins = {}
checks = []
rejections = []

def read(path, digest=None):
    raw = Path(path).read_bytes()
    found = hashlib.sha256(raw).hexdigest()
    assert digest is None or found == digest, ('source authentication', str(path))
    read_pins[str(path)] = found
    return raw

def enc(obj):
    return (json.dumps(obj, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()

def desc(path, raw):
    return {'path': str(path), 'sha256': hashlib.sha256(raw).hexdigest()}

def check(label, value):
    assert value, label
    checks.append(label)

def rejects(label, fun, fragment=None):
    try:
        fun()
    except Exception as exc:
        assert fragment is None or fragment in str(exc), (label, str(exc), fragment)
        checks.append(label)
        rejections.append({'case': label, 'exception': type(exc).__name__, 'message': str(exc)})
        return
    raise AssertionError('unexpected acceptance: ' + label)

raw = read(SOURCE, PIN)
read(O / 'STAGED_CONTRACT.md')
read(O / 'test_staged03.py')
manifest = json.loads(read(O / 'staged-source-manifest.json', '8f0739276eedf14b43d9142c1984a7461f570728251c2440ade6ff9044048b15'))
read(O / 'staged-source-freeze.json', '65bed724621513f354e8f318e811b467caaeb944ad69f6e48b15f93b2e529aa6')
check('sealed staged manifest has 71 pins', len(manifest['checked_files']) == 71)
tree = ast.parse(raw)
calls = {v.func.id if isinstance(v.func, ast.Name) else v.func.attr if isinstance(v.func, ast.Attribute) else '<dynamic>' for v in ast.walk(tree) if isinstance(v, ast.Call)}
forbidden = {'open', 'read_bytes', 'read_text', 'write_bytes', 'write_text', 'stat', 'lstat', 'scandir', 'walk', 'mkdir', 'listdir', 'iterdir', 'exec', 'eval', '__import__', 'system', 'run', 'Popen', 'now', 'utcnow', 'prepare', 'materialize', 'make_provider', 'create_owner', 'main'}
check('selected module has no filesystem/clock/consumer/execution calls', not (calls & forbidden))
check('no dynamic calls in selected module', '<dynamic>' not in calls)
n = {'__name__': '_independent_pure_validator_review'}
exec(compile(raw, str(SOURCE), 'exec'), n)
fixed = n['FIXED']
T = n['TARGETS']
F = {'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False}
metadata = {v['path']: read(v['path'], v['sha256']) for v in fixed.values()}
oldconfig = json.loads(metadata[fixed['configuration']['path']])
olddecl = json.loads(metadata[fixed['declaration']['path']])
for descriptors in (oldconfig['known_source_anchors'], oldconfig['pending_pre_selection_descriptors']):
    for value in descriptors.values():
        metadata[value['path']] = read(value['path'], value['sha256'])

# Construct three static buffers independently, without invoking any builder.
plan = json.loads(metadata[fixed['plan']['path']])
proposal = json.loads(metadata[fixed['proposal']['path']])
original_proposal = copy.deepcopy(proposal)
check('exact five proposed capture changes', len(plan['proposed_capture_path_changes']) == 5)
for key, value in plan['proposed_capture_path_changes'].items():
    check('old capture source join ' + key, proposal['paths']['capture'][key] == value['old'])
    proposal['paths']['capture'][key] = value['proposed']
proposal.update(lexical_absence_observed_now_not_reservation_or_runtime_scan=False, existing_path_collisions=None, source_only=True, scope='Held source path proposal only; no current filesystem absence observation or reservation.')
proposal_bytes = enc(proposal)
template = json.loads(metadata[fixed['template']['path']])
template['known_source_anchors']['root_paths_proposal'] = desc(T['proposal'], proposal_bytes)
template['known_source_anchors'].update(copy.deepcopy(plan['retain_old_selected_authority_aliases']))
template['known_source_anchors']['syntax_candidate_freeze'] = copy.deepcopy(fixed['freeze'])
template['explicit_source_map_closures'].extend(copy.deepcopy(plan['retain_old_planner_shallow_maps']))
template_bytes = enc(template)
planner_text = metadata[fixed['planner']['path']].decode()
nodes = [v for v in ast.parse(planner_text).body if isinstance(v, ast.Assign) and len(v.targets) == 1 and isinstance(v.targets[0], ast.Name) and v.targets[0].id == 'TEMPLATE']
check('one baseline planner template slot', len(nodes) == 1)
v = nodes[0].value
lines = planner_text.splitlines(keepends=True)
start = sum(map(len, lines[:v.lineno-1])) + v.col_offset
end = sum(map(len, lines[:v.end_lineno-1])) + v.end_col_offset
planner_bytes = (planner_text[:start] + repr(desc(T['template'], template_bytes)) + planner_text[end:]).encode()
files = {T['proposal']: proposal_bytes, T['template']: template_bytes, T['planner']: planner_bytes}
metadata.update(files)
check('all six template slots remain null', len(template['pending_pre_selection_descriptors']) == 6 and all(v is None for v in template['pending_pre_selection_descriptors'].values()))
check('ten complete named map rows', len(template['explicit_source_map_closures']) == 10)
check('six ancestry aliases retained', len(plan['retain_old_selected_authority_aliases']) == 6)
check('DEST and every boundary/writer path unchanged', proposal['paths']['capture']['DEST'] == original_proposal['paths']['capture']['DEST'] and all(proposal['paths'][k] == original_proposal['paths'][k] for k in ('boundary', 'writer')))

# Fictional records exist only in this process. Nothing below writes them.
prefix = str(HERE) + '/fictional-memory-only/'
static_pins = {p: hashlib.sha256(b).hexdigest() for p, b in files.items()}
peer = dict(source_review_passed=True, blocking_findings=[], checked_files=static_pins, **F)
peerraw = enc(peer)
peerref = desc(prefix + 'planner-peer.json', peerraw)
root = dict(issuer='root', source_review_passed=True, blocking_findings=[], checked_files=static_pins, independent_source_review=peerref, **F)
rootraw = enc(root)
rootref = desc(prefix + 'planner-root.json', rootraw)
metadata.update({peerref['path']: peerraw, rootref['path']: rootraw})
role = json.loads(metadata[fixed['role']['path']])
role['paths'] = copy.deepcopy(proposal['paths'])
role['source_references']['path_proposal'] = desc(T['proposal'], proposal_bytes)
role['source_references']['pending_selection_contract'] = desc(T['template'], template_bytes)
role['recorded_utc'] = '2001-02-03T04:05:06+00:00'
role['root_planner_authorship_clarification'] = 'Independent fictional in-memory source test; no actual authority.'
roleref = desc(prefix + 'role.json', enc(role))
metadata[roleref['path']] = enc(role)
dp = dict(schema='promotion_v13_retry_driver_parameters_v1', planner_root=rootref, planner_peer=peerref, **F)
params = dict(schema='promotion_v13_retry_resolved_selection_parameters_v1', driver_parameters=dp, role_contract=roleref, **F)
config = copy.deepcopy(template)
pending = copy.deepcopy(oldconfig['pending_pre_selection_descriptors'])
pending.update(selection_assembler_source=desc(T['planner'], planner_bytes), selection_assembler_source_root=rootref, selection_assembler_source_peer=peerref, role_specific_pre_selection_static_contract=roleref)
config['pending_pre_selection_descriptors'] = pending
known = config['known_source_anchors']

# Independent finite union/provenance oracle; never recursively follows a pin.
terms = []
projection = json.loads(metadata[known['base_projection']['path']])
terms.append(('fixed_physical_projection', projection['physical_input_refs']))
terms.append(('fixed_static_anchor', {d['path']: d['sha256'] for d in known.values()}))
terms.append(('resolved_static_anchor', {d['path']: d['sha256'] for d in pending.values()}))
for row in config['explicit_source_map_closures']:
    record = json.loads(metadata[row['descriptor']['path']])
    check('complete named map count ' + row['role'], len(record['checked_files']) == row['declared_count'])
    terms.append((row['role'] + '.checked_files', record['checked_files']))
reviews = ('downstream_component_peer', 'downstream_component_root', 'selection_assembler_source_peer', 'selection_assembler_source_root')
for name in reviews:
    terms.append((name + '.checked_files', json.loads(metadata[pending[name]['path']])['checked_files']))
terms.append(('fixed_selection_contract', {T['template']: hashlib.sha256(template_bytes).hexdigest()}))
pins, origins = {}, {}
for label, mapping in terms:
    for path, digest in mapping.items():
        assert path not in pins or pins[path] == digest
        pins[path] = digest
        origins.setdefault(path, []).append(label)
check('all 15714 original exact pins retained', len(olddecl['input_refs']) == 15714 and all(pins.get(p) == h for p, h in olddecl['input_refs'].items()))
check('exact missing 937-byte freeze selected', len(metadata[fixed['freeze']['path']]) == 937 and pins[fixed['freeze']['path']] == fixed['freeze']['sha256'])
check('all known and resolved anchors included', all(pins[d['path']] == d['sha256'] for d in list(known.values()) + list(pending.values())))
check('old declaration is not selected', fixed['declaration']['path'] not in pins)
check('all ten named and four current review maps fully included', all(all(pins[p] == h for p, h in mapping.items()) for label, mapping in terms if label.endswith('.checked_files')))
decl = copy.deepcopy(olddecl)
auth = {T['template']: hashlib.sha256(template_bytes).hexdigest()}
for d in list(known.values()) + list(pending.values()):
    auth[d['path']] = d['sha256']
decl.update(input_refs=dict(sorted(pins.items())), origins={p: origins[p] for p in sorted(origins)}, file_count=len(pins), authenticated_source_metadata=dict(sorted(auth.items())))
validate = n['validate_resolved_declaration']
report = validate(params, metadata, config, decl)
check('independently assembled fictional declaration validates', report['source_only_validation_passed'] is True and report['selected_count'] == len(pins))
check('no authority or final U admission', all(report[k] is False for k in F) and report['complete_final_U_K_R_admitted'] is False)
check('H reserve and later K/R are separate', report['initial_SC_plus_H_count_fits'] is True and report['necessary_SC_plus_H_K_R_slots_before_other_U_fit'] == (len(pins) <= 16381) and report['later_U_plus_K_R_requires_U_at_most'] == 16382)

for label, path in [('old pin', next(iter(olddecl['input_refs']))), ('freeze', fixed['freeze']['path']), ('new planner', T['planner']), ('new role', roleref['path'])]:
    bad = copy.deepcopy(decl); del bad['input_refs'][path]; bad['file_count'] -= 1
    rejects('removed ' + label, lambda bad=bad: validate(params, metadata, config, bad), 'exact complete derived declaration')
for field, value in [('file_count', True), ('base_file_count', True), ('origins', {}), ('authenticated_source_metadata', {}), ('physical_bytes', 0), ('generated_history', {}), ('binding_recorded_utc', '2000-01-01Z'), ('execution_authorization', True), ('proof_acceptance', True), ('full_port_complete', True)]:
    bad = copy.deepcopy(decl); bad[field] = value
    rejects('declaration rejects ' + field, lambda bad=bad: validate(params, metadata, config, bad))
for index, row in enumerate(config['explicit_source_map_closures']):
    bad = copy.deepcopy(config); del bad['explicit_source_map_closures'][index]
    rejects('cannot omit named map ' + row['role'], lambda bad=bad: validate(params, metadata, bad, decl), 'all fixed resolved fields unchanged')
for field, value in [('history', {'jobs': 14}), ('phase_equations', {}), ('limits', {})]:
    bad = copy.deepcopy(config); bad[field] = value
    rejects('fixed configuration rejects ' + field, lambda bad=bad: validate(params, metadata, bad, decl), 'all fixed resolved fields unchanged')
for field, value in [('issuer', 'peer'), ('runtime_admission', True), ('physical_identity_or_current_absence_observed', True), ('recorded_utc', '2001-02-03T04:05:06+01:00'), ('source_only', False), ('later_required_controls', {}), ('allocation_obligations', []), ('unreviewed_field', False)]:
    badrole = copy.deepcopy(role); badrole[field] = value
    rr = desc(roleref['path'], enc(badrole)); mm = dict(metadata); mm[rr['path']] = enc(badrole)
    pp = copy.deepcopy(params); pp['role_contract'] = rr
    cc = copy.deepcopy(config); cc['pending_pre_selection_descriptors']['role_specific_pre_selection_static_contract'] = rr
    rejects('rehashed role rejects ' + field, lambda pp=pp, mm=mm, cc=cc: validate(pp, mm, cc, decl))
for key in ('pending_selection_contract', 'path_proposal', 'downstream_transformer_root'):
    badrole = copy.deepcopy(role); badrole['source_references'][key] = desc(prefix + 'unjoined.json', b'{}')
    rr = desc(roleref['path'], enc(badrole)); mm = dict(metadata); mm[rr['path']] = enc(badrole)
    pp = copy.deepcopy(params); pp['role_contract'] = rr
    cc = copy.deepcopy(config); cc['pending_pre_selection_descriptors']['role_specific_pre_selection_static_contract'] = rr
    rejects('rehashed role source join ' + key, lambda pp=pp, mm=mm, cc=cc: validate(pp, mm, cc, decl), 'role source reference joins')
for key in params:
    pp = copy.deepcopy(params); del pp[key]
    rejects('missing closed parameter ' + key, lambda pp=pp: validate(pp, metadata, config, decl), 'closed stage parameters')
for p in list(T.values()) + [n['E'] + '/persistent-string-promotion-boundary-preparation-root-launch-v11/x', n['E'] + '/persistent-string-promotion-boundary-preparation-acceptance-contract-v11.json', n['D'] + '/source-resolution-observation-new/x'] + [proposal['paths']['capture']['DEST'] + '/x']:
    rejects('external review/role excludes ' + p, lambda p=p: n['external_path']({'path': p, 'sha256': '0' * 64}, files), 'external review/role must not alias')
for path, digest in [('/tmp/foreign', '0'*64), (n['R'] + '/../escape', '0'*64), (n['C'] + '/.env', '0'*64), ('/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12', '0'*64), (n['C'] + '/x', 'A'*64)]:
    rejects('selected domain rejects ' + path + ':' + digest[:1], lambda path=path, digest=digest: n['selected_pin'](path, digest))
for rawbad in (b'{"x":0,"x":1}', b'{"x":NaN}', b'{"x":Infinity}', b'{"x":-Infinity}', b'{"x":1e999}'):
    rejects('strict JSON rejects ' + rawbad.decode(), lambda rawbad=rawbad: n['strict'](rawbad))
for label, values in [('mutable leaf', {'p': bytearray(b'x')}), ('leaf cap', {'p': b'x'*(32*2**20+1)}), ('total cap', {str(i): b'x'*(32*2**20) for i in range(5)})]:
    rejects('metadata rejects ' + label, lambda values=values: n['Metadata'](values), 'bounded immutable metadata')
ledger = n['Metadata']({})
ledger.claim(n['C'] + '/unread.json', '1'*64)
check('claim ledger does not read or expand checked metadata', ledger.checked == {} and len(ledger.declared) == 1)
rejects('claim ledger conflict', lambda: ledger.claim(n['C'] + '/unread.json', '2'*64), 'conflicting declared clearance pins')
ledger = n['Metadata'](metadata); ledger.raw(peerref)
rejects('claim conflicts with authenticated read', lambda: ledger.claim(peerref['path'], '0'*64), 'declaration conflicts with authenticated metadata')
ledger = n['Metadata'](metadata); ledger.claim(peerref['path'], '0'*64)
rejects('authenticated read conflicts with earlier claim', lambda: ledger.raw(peerref), 'read conflicts with declared clearance pin')

line_anchors = {}
for v in tree.body:
    if isinstance(v, (ast.FunctionDef, ast.ClassDef)) and v.name in {'Metadata', 'strict', 'descriptor', 'selected_pin', 'future_paths', 'external_path', 'clearance', '_static', '_driver', 'validate_resolved_declaration'}:
        line_anchors[v.name] = {'first_line': v.lineno, 'last_line': v.end_lineno}
result = {
    'schema': 'promotion_v13_resolved_validator_independent_source_review_v1',
    'source': desc(SOURCE, raw), 'source_review_passed': True,
    'blocking_findings': [], 'checks': checks, 'check_count': len(checks),
    'rejections': rejections, 'rejection_count': len(rejections),
    'source_line_anchors': line_anchors, 'checked_files': dict(sorted(read_pins.items())),
    'fictional_union_count': len(pins), 'old_pin_count': 15714, 'named_shallow_maps': 10,
    'current_review_maps': 4, 'fictional_authority_and_declaration_in_memory_only': True,
    'actual_resolved_declaration_validated': False, 'selected_payloads_read_or_statted': False,
    'production_planner_driver_provider_consumer_or_proof_executed': False,
    'actual_target_writes': False, 'initial_SC_reserves_H': True,
    'later_K_R_budget_is_necessary_only': True, 'final_U_admitted': False,
    'limitations': [
        'Fictional positive fixture is not an actual root clearance, selected declaration, physical capture, or proof result.',
        'Nested role references are validated as closed descriptors with the three explicit source joins; they do not recursively expand selection.',
        'Exact H size, physical bytes, generated history, later U controls, K/R admission and final audits remain downstream obligations.'
    ], **F
}
with (HERE / 'review.json').open('x') as f:
    json.dump(result, f, sort_keys=True, indent=2); f.write('\n')
print(json.dumps({'review': desc(HERE / 'review.json', enc(result)), 'checks': len(checks), 'rejections': len(rejections), 'fictional_union_count': len(pins), 'actual_resolved_declaration_validated': False, **F}, sort_keys=True))
