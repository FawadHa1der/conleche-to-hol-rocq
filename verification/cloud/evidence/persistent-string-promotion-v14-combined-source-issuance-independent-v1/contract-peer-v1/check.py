"""Static selected issuance-audit source review; never invokes that audit."""
import ast,hashlib,json
from pathlib import Path
HERE=Path(__file__).parent;P=HERE.parent
source=P/'review.draft02.py';old=P/'review.draft01.py';raw=source.read_bytes();oldraw=old.read_bytes();tree=ast.parse(raw);defs={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
checks=[]
def check(v,label):
 if not v:raise AssertionError(label)
 checks.append(label)
def sha(b):return hashlib.sha256(b).hexdigest()
def text(name):return ast.get_source_segment(raw.decode(),defs[name])
check(sha(raw)=='65383d56e13a5857f3c6eb0e6af25cd0d6136dd0bd1c9044fb38d269208fbd60'and len(raw)==20926,'selected02 exact source hash/length')
check(sha(oldraw)=='b3664db45774e5938fc1dea01762c861949fd282df1a5c59665c26ff074bae9a','uninvoked draft01 preserved')
assigns={t.id:n.value for n in tree.body if isinstance(n,ast.Assign)for t in n.targets if isinstance(t,ast.Name)}
check(ast.literal_eval(assigns['ROOT_FIELDS'])==set('schema issuer recorded_utc source_review_passed blocking_findings checked_files independent_source_review execution_authorization proof_acceptance full_port_complete'.split()),'root closed10 exact semantic source schema')
check(ast.literal_eval(assigns['PEER_FIELDS'])==set('schema reviewer recorded_utc source_review_passed blocking_findings checked_files scope offline_source_review_provenance execution_authorization runtime_admission proof_acceptance full_port_complete'.split()),'peer closed12 exact held schema')
check(isinstance(assigns['FIXED'],ast.Dict)and len(assigns['FIXED'].keys)==13,'finite13 fixed source/metadata inputs')
check(not any(isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id in ['exec','eval','compile','__import__']for n in ast.walk(tree)),'no operational source execution/dynamic import')
check(all(not isinstance(n,ast.ImportFrom)or n.module in ['datetime','pathlib']for n in tree.body),'only datetime/pathlib from-imports')
check(all(a.name in ['ast','hashlib','json','os','re','stat','sys']for n in tree.body if isinstance(n,ast.Import)for a in n.names),'only standard source-analysis imports')
reader=text('raw');review=text('review')
check("p.suffix in {'.json','.py'}"in reader and 'p.is_relative_to(C)'in reader,'reader limited to canonical cloud source/metadata suffixes')
check("f.read(16*1024*1024+1)"in reader and 'len(b)<=16*1024*1024' in reader,'actual reader byte cap replaces unbounded read_bytes')
check('sha(b)==h'in reader and 'len(b)==s.st_size==opened.st_size'in reader,'expected byte digest and observed sizes checked')
check("for d in offline.values():"in review and "set(offline)=={'held_helper_root','helper','helper_freeze','helper_manifest','helper_peer'}"in review,'draft01 list/dict mismatch corrected to closed5 map values')
check("peer_ref=ref(parameters['canonical_peer'],PEER);root_ref=ref(parameters['canonical_root'],ROOT)"in review,'independently supplied descriptors checked against fixed canonical roles')
check("peer_bytes==source['held_peer']"in review,'canonical peer must be exact held bytes')
check("root['independent_source_review']==peer_ref"in review,'root binds exact independently supplied canonical peer descriptor')
check("expected={**known,PEER:peer_ref['sha256']}"in review and "root['checked_files']==expected"in review and "len(expected)==len(root['checked_files'])==901"in review,'exact root901 equals known peer900 plus actual peer hash')
check("PEER not in known and ROOT not in known"in review and "ROOT not in root['checked_files']"in review,'root and peer self cycles excluded')
check("utc(peer['recorded_utc'])<=utc(root['recorded_utc'])"in review and "utc(generation['recorded_utc'])==utc(root['recorded_utc'])"in review,'timestamps compare explicit source events only')
check("'timestamp_scope':'Peer UTC is its source-review construction event"in review and 'Inventory/tool966888 have no invented UTC.'in review,'report disclaims placement/receipt-time inference')
check("required_mat_predicate==root['checked_files']"in review and "MAT8 still selects historicalV13; compatibility is predicate-only"in review,'MAT8 predicates checked with explicit future-retarget limitation')
check("'MAT9_finalized_or_source_reviewed':False"in review,'audit cannot claim MAT9 completion')
check("'physical_source_scan_repeated':False"in review and "'source_observation_is_new_current_identity_or_SC_authority':False"in review,'prior900 source observation distinguished from current physical authority')
check("recipe=byref(plan['current_recipe']);modules=byref(recipe['plan']);pins=byref(recipe['pins'])"in review,'only explicit three source-plan descriptor reads for current694 metadata')
check("generation['canonical_peer']==actual_peer and generation['canonical_root']==actual_root"in review,'actual generation joins independently hashed canonical descriptors')
check("set(generation)==generation_fields"in review,'closed24 actual generation fields enforced')
check("receipt['arguments']==expected_args"in review and "'max_output_tokens':3000"in review,'actual issuance argument envelope preserved without invented yield')
check("result['chunk_id']=='995d40'"in review and "result['exit_code']==0"in review,'fixed successful actual issuance tool return')
check("emitted['canonical_peer']==actual_peer and emitted['canonical_root']==actual_root"in review and "emitted['generation']=={'path':str(FIXED['issuance_generation'][0])"in review,'receipt stdout joins actual files and immutable generation')
check("'root_recorded52_metadata_claims_all_reread':False"in review,'report distinguishes authenticated root52-file claim from repeated rehash')
for k in ['canonical_writes_by_this_audit','operational_sources_imported_or_executed','runtime_admission','execution_authorization','proof_acceptance','full_port_complete']:check("'"+k+"':False"in review,'false output authority '+k)
main=tree.body[-1];check(isinstance(main,ast.If)and "with (O/'review.json').open('xb')"in ast.get_source_segment(raw.decode(),main),'only own actual-review report written exclusively')
check("for p,d in claimed.items():"in review and "if p in observed:need(d==observed[p]"in review,'root52 metadata claims compared without following each path')
report={'schema':'independent_combined_source_issuance_contract_source_review_v1','selected_source':{'path':str(source),'sha256':sha(raw),'bytes':len(raw)},'source_review_passed':True,'blocking_findings':[],'check_count':len(checks),'checks':checks,'draft01_source_findings':{'path':str(old),'sha256':sha(oldraw),'invoked_by_this_review':False,'findings':['offline_five.descriptors is a keyed5 dictionary, not a list; draft02 requires exact keys and iterates values.','raw pre-size check plus unbounded read_bytes did not enforce a hard read limit; draft02 reads at most16MiB+1 and checks cap.'],'resolved_in_selected_draft02':True},'bounded_actual_metadata_shape_inspection':{'tool_chunk':'3b9883','exit_code':0,'generation_fields':24,'canonical_root_fields':10,'issuance_argument_keys':['cmd','max_output_tokens','workdir'],'plan_current_recipe_descriptor_fields':['path','sha256'],'recipe_plan_descriptor_fields':['path','sha256'],'recipe_pins_descriptor_fields':['path','sha256'],'current_module_metadata_count':694,'all_three_conserved_body_sha256s_matched':True},'function_citations':{n:{'line':defs[n].lineno,'end_line':defs[n].end_lineno,'body_sha256':sha(text(n).encode())}for n in ['raw','utc','review']},'actual_review_function_invoked':False,'actual_reader_function_invoked':False,'actual900_leaf_scan_repeated':False,'guard_outer_MAT_provider_executed':False,'root_or_canonical_control_written':False,'limitations':['This is a static source/contract and bounded actual metadata-shape review. It does not issue the actual source-issuance acceptance report; parent invokes the selected audit separately.','The audit authenticates prior900 source-byte observations, not current identity/absence or SC/payload capture.','MAT8 compatibility is predicate-only; its fixed SOURCES still selectV13. MAT9/final U/gate/kernel/proof acceptance remain separate.','Root52 recorded metadata claims are checked as metadata and overlap joins; neither this source review nor the selected audit reruns all52 or900 source reads.','Original receipt timestamps are not inferred; only explicit source-review/clearance event ordering is checked.'],'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
out=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
with(HERE/'review.json').open('xb')as f:f.write(out)
print(json.dumps({'checks':len(checks),'review':{'path':str(HERE/'review.json'),'sha256':sha(out),'bytes':len(out)},'actual_audit_invoked':False,'full_port_complete':False},sort_keys=True))
