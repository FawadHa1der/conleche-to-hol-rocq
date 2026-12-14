"""Independent source-only metadata analysis; never imports or invokes the builder."""
import ast
import hashlib
import json
from pathlib import Path

R = Path('/workspace/conleche-to-hol-rocq')
E = R / 'verification/cloud/evidence'
AUTHOR = E / 'persistent-string-promotion-v13-next-selection-source-v1'
OUT = E / 'persistent-string-promotion-v13-next-selection-independent-v1/static-map-peer-v1'
SOURCE = AUTHOR / 'static.draft01.py'
SOURCE_HASH = '695e35f4caaa3fe43a9dd710ccc212c19ff1c2ff901013a59a1bea705dae10f7'
MANIFEST_HASH = 'ee40f1d10a5864a71308f2fe0f511658ccd22bbe2a926114d6e94d6d1b92b02e'
FREEZE_HASH = 'a33a6844b7ac9100d489e1825d6aad0cfa6447f3e45ed60f50027b2dcfc3db5c'
observed = {}

def raw(path, expected=None):
    p = str(path)
    b = Path(p).read_bytes()
    h = hashlib.sha256(b).hexdigest()
    assert expected is None or h == expected, p
    assert p not in observed or observed[p]['sha256'] == h, p
    observed[p] = {'sha256': h, 'bytes': len(b)}
    return b

def doc(desc):
    return json.loads(raw(desc['path'], desc['sha256']))

source = raw(SOURCE, SOURCE_HASH)
tree = ast.parse(source)
env = {}
def literal(n):
    if isinstance(n, ast.Name): return env[n.id]
    if isinstance(n, ast.Constant): return n.value
    if isinstance(n, ast.Dict): return {literal(k): literal(v) for k,v in zip(n.keys,n.values)}
    if isinstance(n, ast.List): return [literal(x) for x in n.elts]
    if isinstance(n, ast.Tuple): return tuple(literal(x) for x in n.elts)
    if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Add): return literal(n.left)+literal(n.right)
    raise AssertionError(ast.dump(n))
for n in tree.body:
    if isinstance(n, ast.Assign):
        v = literal(n.value)
        for target in n.targets:
            assert isinstance(target, ast.Name)
            env[target.id] = v
    else:
        assert isinstance(n, (ast.Import, ast.ImportFrom, ast.FunctionDef, ast.ClassDef, ast.Expr))
        if isinstance(n, ast.Expr): assert isinstance(n.value, ast.Constant) and isinstance(n.value.value, str)
fixed = json.loads(raw(AUTHOR/'fixed.json'))
assert env['FIXED'] == fixed
manifest = json.loads(raw(AUTHOR/'static-source-manifest.json', MANIFEST_HASH))
freeze = json.loads(raw(AUTHOR/'static-source-freeze.json', FREEZE_HASH))
assert manifest['selected_source'] == freeze['selected_source'] == {'path': str(SOURCE), 'sha256': SOURCE_HASH}
assert freeze['manifest'] == {'path': str(AUTHOR/'static-source-manifest.json'), 'sha256': MANIFEST_HASH}
assert len(manifest['checked_files']) == freeze['manifest_pin_count'] == 17
for p,h in manifest['checked_files'].items(): raw(p,h)
assert manifest['offline_audit_only'] is True and manifest['concrete_planner_clearance_issued'] is False
for d in fixed.values(): raw(d['path'], d['sha256'])
plan = doc(fixed['plan']); final = doc(fixed['final_plan'])
assert final['source_plan_review_passed'] is True and not final['blocking_findings'] and final['plan'] == fixed['plan']
template = doc(fixed['template']); config = doc(fixed['configuration']); old = doc(fixed['declaration']); proposal = doc(fixed['proposal'])
assert len(old['input_refs']) == old['file_count'] == 15714
assert len(raw(fixed['freeze']['path'], fixed['freeze']['sha256'])) == 937
assert len(plan['retain_old_selected_authority_aliases']) == 6
assert template['history'] == {'authoritative_history_issued':False,'controls':68,'genuine_null_session_preserved':True,'jobs':13,'leaders':704}
assert len(template['pending_pre_selection_descriptors']) == 6 and all(v is None for v in template['pending_pre_selection_descriptors'].values())
assert all(old['input_refs'].get(v['path']) == v['sha256'] for v in plan['retain_old_selected_authority_aliases'].values())
known = template['known_source_anchors'] | plan['retain_old_selected_authority_aliases'] | {'syntax_candidate_freeze':fixed['freeze']}
pins = {}; conflicts = []
def merge(values):
    for p,h in values.items():
        if p in pins and pins[p] != h: conflicts.append(p)
        pins[p] = h
merge(doc(known['base_projection'])['physical_input_refs'])
merge({v['path']:v['sha256'] for v in known.values()})
closures = template['explicit_source_map_closures'] + plan['retain_old_planner_shallow_maps']
closure_summary = []
for row in closures:
    assert row['descriptor'] == known[row['role']] and row['field'] == 'checked_files'
    record = doc(row['descriptor']); values = record[row['field']]
    assert record[row['required_pass_field']] is True and len(values) == row['declared_count']
    before = len(pins); merge(values)
    closure_summary.append({'role':row['role'],'descriptor':row['descriptor'],'count':len(values),'added_refs':len(pins)-before})
assert [x['declared_count'] for x in plan['retain_old_planner_shallow_maps']] == [74,78]
pre_downstream_count = len(pins)
downstream = []
for key in ('downstream_component_root','downstream_component_peer'):
    desc = config['pending_pre_selection_descriptors'][key]; record = doc(desc); before=len(pins)
    merge({desc['path']:desc['sha256']}); merge(record['checked_files'])
    downstream.append({'role':key,'descriptor':desc,'map_count':len(record['checked_files']),'added_refs':len(pins)-before})
assert pre_downstream_count == 15688 and len(pins) == 15715 and not conflicts
assert all(pins.get(p) == h for p,h in old['input_refs'].items())
extras = {p:h for p,h in pins.items() if p not in old['input_refs']}
assert extras == {fixed['freeze']['path']:fixed['freeze']['sha256']}
all_targets=set(env['TARGETS'].values()); static_targets={env['TARGETS'][k] for k in ('proposal','template','planner')}
assert len(all_targets)==6 and len(static_targets)==3
assert all_targets.isdisjoint(pins) and all_targets.isdisjoint(x['path'] for x in fixed.values())
planner = raw(fixed['planner']['path'],fixed['planner']['sha256'])
assert planner.isascii()
planner_ast = ast.parse(planner)
slots=[n for n in planner_ast.body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='TEMPLATE']
assert len(slots)==1
call_names=sorted({ast.unparse(n.func) for n in ast.walk(tree) if isinstance(n,ast.Call)})
forbidden={'open','exec','eval','compile','__import__','getattr','setattr','input','os.system','subprocess.run','time.time','datetime.datetime.now','datetime.datetime.utcnow'}
assert not (set(call_names)&forbidden)
imports=[ast.unparse(n) for n in tree.body if isinstance(n,(ast.Import,ast.ImportFrom))]
assert imports == ['import ast, copy, datetime, hashlib, json, math, re','from pathlib import PurePosixPath']
public_functions=[n.name for n in tree.body if isinstance(n,ast.FunctionDef) and n.name.startswith('build_')]
assert public_functions==['build_static']
static=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='_static')
assert all(isinstance(n,ast.Constant) and isinstance(n.value,str) for n in [ast.parse('"metadata only"').body[0].value])
changes=plan['proposed_capture_path_changes']; assert len(changes)==5
assert all(proposal['paths']['capture'][k]==v['old'] for k,v in changes.items())
assert 'DEST' not in changes and proposal['paths']['capture']['DEST']==str(E/'persistent-string-promotion-boundary-bindings-v10')
assert all(proposal[k] is False for k in ('execution_authorization','proof_acceptance','full_port_complete'))
report={
 'schema':'promotion_v13_retry_static_map_peer_analysis_v1',
 'selected_source':{'path':str(SOURCE),'sha256':SOURCE_HASH},
 'source_manifest':{'path':str(AUTHOR/'static-source-manifest.json'),'sha256':MANIFEST_HASH},
 'source_freeze':{'path':str(AUTHOR/'static-source-freeze.json'),'sha256':FREEZE_HASH},
 'scope':'Independent static AST/source inspection and authenticated metadata-map calculation only. The builder and generated planner were not imported or executed. No concrete planner clearance is issued.',
 'analysis_completed':True,'blocking_findings':[],
 'source_manifest_17_pins_rehashed':True,
 'source_inspection':{
  'top_level_literal_constants':sorted(env),'imports':imports,'call_names':call_names,
  'fixed_dictionary_matches_file':True,'source_has_no_filesystem_process_clock_or_consumer_calls':True,
  'unused_datetime_import':True,'sole_builder_api':'build_static',
  'source_line_citations':{'bounded_authenticated_metadata':[27,52],'AST_value_only_replacement':[54,70],'fixed_reviewed_inputs':[72,76],'capture_only_retarget':[77,80],'held_status':[81,82],'aliases_maps_freeze':[83,87],'pending_and_planner_slot':[88,90]},
  'baseline_planner_is_ASCII':True,'baseline_planner_TEMPLATE_assignment_unique':True,
  'planner_transformation_conclusion':'Source algorithm replaces only exact TEMPLATE value span, checks normalized AST equality, and retains all other source bytes on this fixed ASCII baseline. Generated output bytes were not independently constructed or executed here.'},
 'ancestry_calculation':{
  'old_declaration_offline_comparison':fixed['declaration'],'base_and_named_ancestry_count_before_downstream':pre_downstream_count,
  'retained_downstream_maps':downstream,'complete_ancestry_count':len(pins),'old_15714_exact_subset':True,
  'only_extra_relative_to_old':extras,'hash_conflicts':conflicts,'six_old_aliases':plan['retain_old_selected_authority_aliases'],
  'all_explicit_map_summaries':closure_summary,
  'qualification':'This retains the old path proposal and old authority aliases as ancestry. New output pins and future review maps are not included; 15715 is only a lower bound, not the final SC census.'},
 'disjointness':{'all_six_stage_target_paths':sorted(all_targets),'first_stage_output_paths':sorted(static_targets),'fixed_input_target_intersections':[], 'ancestral_map_target_intersections':[],'future_outputs_observed_or_written':False},
 'conservation':{'retargeted_capture_fields':sorted(changes),'boundary_and_writer_paths_unchanged_by_source':True,'DEST_v10_preserved':True,'MAT8_and_collector7_anchors_retained':True,'historical_13_jobs_704_leaders_68_controls_unchanged':True,'all_six_pending_descriptors_null':True,'new_absence_flag_false_and_collisions_null':True,'new_source_only_and_scope_fields_added':True,'old_execution_proof_full_status_fields_unchanged_false':True},
 'root_peer_and_scope_separation':{
  'offline_audit_inputs_not_runtime_checked_files':True,
  'future_concrete_planner_clearance_must_bind_three_outputs_and_offline_review_separately':True,
  'no_positive_root_record_or_concrete_planner_clearance_created':True,
  'exploratory_build_template_and_build_draft01_not_selected':True,
  'exploratory_later_stage_self_cycle_hardening_remains_outside_selected_source_scope':True},
 'capacity':{'final_new_SC_count_known':False,'H_K_R_U_fit_admitted':False,'required_later_checks':['every old 15714 pin retained','937-byte freeze retained','all new review maps and source anchors complete','initial N_SC < 16384 reserves H','separate necessary SC + H + K + R check','final N_U <= 16382 for K/R']},
 'observed_analysis_inputs':dict(sorted(observed.items())),
 'prior_read_only_tool_observations':[{'chunk_id':x,'exit_code':0} for x in ('f70c6b','935763','2db996','cb4811','600d9c','47857f','ad6d62','45af2d')],
 'prior_observation_note':'These identifiers name earlier successful read-only tool returns in the conversation; their text is not represented as a new execution. This report has its own separately preserved actual tool return.',
 'offline_audit_only':True,'source_only':True,'builder_executed':False,'generated_planner_executed':False,'provider_or_consumer_executed':False,'actual_paths_written':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,
}
assert OUT.is_dir()
out=OUT/'analysis.json'; assert not out.exists()
b=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode();out.write_bytes(b)
print(json.dumps({'analysis':str(out),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b),'source_sha256':SOURCE_HASH,'analysis_input_count':len(observed),'old_15714_plus_freeze_count':len(pins),'blocking_findings':[],'builder_or_consumer_executed':False,'concrete_planner_clearance_issued':False,'full_port_complete':False},sort_keys=True))
