"""Independent selected role-contract and source-phase review. Never runs a consumer."""
import ast,datetime,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
D=E/'persistent-string-promotion-boundary-selection-v10-draft'
OUT=E/'persistent-string-promotion-v13-selection-phase-admission-source-v1'
checked={};checks=[]
def need(value,message):
 if not value:raise ValueError(message)
 checks.append(message)
def read(path,sha=None):
 p=Path(path);need(p.is_relative_to(C)and not p.is_symlink(),'finite source metadata domain '+p.name)
 raw=p.read_bytes();need(len(raw)<=32*2**20,'bounded source metadata '+p.name)
 h=hashlib.sha256(raw).hexdigest();need(sha is None or h==sha,'exact source SHA '+p.name)
 need(str(p)not in checked or checked[str(p)]==h,'consistent source pin '+p.name)
 checked[str(p)]=h;return raw
def doc(path,sha=None):return json.loads(read(path,sha))
def ref(path):return {'path':str(path),'sha256':checked[str(path)]}
def save(path,value):
 with Path(path).open('x')as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')
def defs(text):return {n.name:ast.get_source_segment(text,n)for n in ast.parse(text).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
need(sys.flags.isolated and sys.dont_write_bytecode,'isolated source-only interpreter')
contract_path=D/'role-static-contract-v1/contract-v2.json'
contract=doc(contract_path,'f337ea7bede08bcaa53c15ec032db92eec0334870c32424a19554b4cac72a83e')
old=doc(D/'role-static-contract-v1/contract.json','c0543eecedba0e8915343b8e04e4504a0a89fa439a4482497866b09321d907f9')
need({k for k in old if old[k]!=contract[k]}=={'allocation_obligations','initial_selection_scope','recorded_utc'},'additive contract correction only two narratives and real issue UTC')
need(contract['schema']=='promotion_v13_role_pre_selection_static_contract_v1'and contract['issuer']=='root'and contract['source_only']is True,'root source-only role contract')
for k in ('initial_selection_requires_only_fixed_planner_closure','contract_nested_descriptors_do_not_expand_initial_selection','concrete_capture_embeds_final_binding_and_is_later_control','later_control_closure_must_be_explicit_and_reviewed'):
 need(contract[k]is True,'acyclic contract '+k)
for k in ('physical_identity_or_current_absence_observed','execution_authorization','proof_acceptance','full_port_complete','runtime_admission'):
 need(contract[k]is False,'no actual authority '+k)
refs=contract['source_references'];referenced={}
for name,r in refs.items():
 need(type(r)is dict and set(r)=={'path','sha256'},'exact source reference '+name)
 referenced[name]=doc(r['path'],r['sha256'])
pending=referenced['pending_selection_contract'];paths=referenced['path_proposal']
need(contract['paths']==paths['paths'],'all exact proposed role paths preserved')
need(contract['phase_equations']==pending['phase_equations'],'unchanged S_C/H/U/K/R recurrence')
need(contract['limits']==pending['limits'],'unchanged physical/provider limits and slot reserves')
limits=contract['limits']
need(limits['aggregate_bytes']-limits['provider_index_bytes']-limits['provider_work_bytes']-limits['provider_failed_whole_bytes']==limits['necessary_provider_physical_max_bytes']==1947615720,'exact necessary provider physical maximum')
need(limits['files']==16384 and limits['capture_history_reserved_slots']==1 and limits['capsule_report_reserved_slots']==2,'count cap and disjoint-stage reservations')
for name in ('downstream_transformer_root','core_metadata_transformer_root_for_later_stage'):
 record=referenced[name];need(record['source_review_passed']is True and record['blocking_findings']==[],'actual held transformer root clearance '+name)
 need(record['execution_authorization']is record['proof_acceptance']is record['full_port_complete']is False,'transformer clearance grants no execution '+name)
need('chunks plus joined leaf' in contract['allocation_obligations'][2]and 'second passes stream' in contract['allocation_obligations'][2]and 'slice per block' in contract['allocation_obligations'][2],'correct retained-first-pass and streaming-second-pass wording')
need('supersedes the old phase-analysis phrase' in contract['initial_selection_scope'][2],'old concrete-capture-in-S_C phrase superseded additively')
clar=referenced['phase_ledger_clarification'];clarification=read(clar['clarification']['path'],clar['clarification']['sha256']).decode()
need(clar['new_resource_limit_introduced']is False and clar['whole_python_heap_2GiB_cap_claimed']is False,'clarification introduces no whole-heap cap')
need('External live raw-byte phase ledger' in clarification and 'Python heap and process RSS ledger' in clarification,'raw external and heap/RSS ledgers distinguished')
planner_path=D/'assembler-source-v1/planner.draft03.py'
planner=read(planner_path,'ec1c0319b1aae65a35e3ceec885f41b9029b7db0fe7a5ef22247b96f13afc917').decode()
need("0<len(pins)<MAX_FILES" in planner,'initial declaration reserves one history slot')
need("for name in REVIEW_SLOTS" in planner and "('downstream_component_peer','downstream_component_root','selection_assembler_source_peer','selection_assembler_source_root')" in planner,'only four pending review maps expand')
need("for value in pending.values():raw(value)"in planner and "role_specific_pre_selection_static_contract"not in defs(planner)['derive_declared_selection'],'contract payload does not create implicit nested closure')
need("paths[role]['SELF']"in defs(planner)['_initial_forbidden'],'future concrete role directories excluded from S_C')
capture_path=E/'persistent-string-promotion-boundary-preparation-source-v8/prepare.py'
capture=read(capture_path,'ffc406b39946977a52a1b3e370bee871b35c5074d588979a54d1e683b3a73f15').decode()
writer_path=E/'persistent-string-promotion-gate-materialization-source-v5/materialize.py'
source_manifest=doc(E/'persistent-string-promotion-v13-downstream-summary-integration-source-v1/manifest.json','0849ef7b18637951a6e363c7144622d3a381aabc8f2683ec5bb13fc8179d518c')
need(source_manifest['files'][str(writer_path)]=='de5a060168f8a68851948289f20daa191035bfb0f0da35daae5a2301f67eae77','writer baseline from authenticated existing source manifest')
writer=read(writer_path,'de5a060168f8a68851948289f20daa191035bfb0f0da35daae5a2301f67eae77').decode()
for label,source in [('capture',capture),('writer',writer)]:
 d=defs(source);need("chunks.append(block)"in d['read_leaf']and"b''.join(chunks)"in d['read_leaf'],label+' retained first pass chunks and join')
 need("min(1048576,remaining)"in d['read_leaf'],label+' unchanged 1MiB read block')
mat_path=E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py'
mat=read(mat_path,'5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71').decode()
m=defs(mat)
need(m['prepare'].index('memory.add_history(history)')<m['prepare'].index("h['new_representation_provider'](inputs)"),'history charged before provider owner creation')
need("prepared_context=reuse_prepared_context(binding,buffers,prepared_context)"in m['materialize'],'materializer supports exact context reuse')
need(m['prepare'].count('finish_phase()')==1,'prepare has one completed phase summary')
down_path=E/'persistent-string-promotion-v13-downstream-summary-integration-source-v1/build.py'
down=read(down_path,'3a25e4cc1e7e5e7d0b2bccbd93294dcf1ad28482dc5608a3bb44ccb4d942289f').decode()
need('prepared_context=returned'in down,'writer transformer supplies same seven-tuple')
fr_path=E/'persistent-string-promotion-v13-downstream-summary-integration-source-v1/integration_fragments.py'
fr=read(fr_path,'98e7307e50b11235c4c1f60459f13c85f519dc715ff362f4a6eecaec1b8dd51e').decode()
f=defs(fr)
need("memory.buffers[p]is raw" in f['full_prepare'],'capture summary preserves actual retained byte identities')
need("history_raw=encode(result['history']);result_raw=encode(result)"in f['full_prepare'],'capture returned history and preparation encodings can overlap')
need("historical_summary_sizes(memory.pins,memory.buffers)" in f['full_prepare'],'initial summary includes generated history per-path census')
need('original_physical_pins' in f['replay_preparation']and'expanded_physical_pins'in f['replay_preparation'],'boundary authenticates separate original and expanded summary census')
summary_path=E/'persistent-string-promotion-historical-representation-summary-source-v1/summary_contract.py'
summary=read(summary_path,'016d30d8b3769ffb3e23ef0d97faa4b4f91880ac1a1aa70bbd5a6944fae68277').decode()
need('physical_bytes + INDEX_BYTES + WORK_BYTES + FIXED_POST_DERIVED_BYTES' in summary,'fixed nominal provider arithmetic remains an executable summary predicate')
read(Path(__file__));read(OUT/'phase_arithmetic.py');read(OUT/'test_arithmetic.py')
ledger={
 'schema':'promotion_v13_source_phase_ledger_v1','source_only':True,
 'initial_selection':'Exactly planner03 declaration. No concrete capture, binding, self-config or implicit nested contract closure.',
 'prepare_physical_set':'S_C disjoint-union H; owner constructed only after H is present.',
 'boundary_physical_set':'U disjoint-union K, where reviewed U includes S_C/H plus complete required capture/scan/source controls.',
 'writer_physical_set':'U disjoint-union K disjoint-union R; actual boundary checked_files equals S_B.',
 'first_pass_raw_envelope':'max_i(prefix_i + 2*size_i) plus separately live bootstrap raw buffers. Formula is a source-derived upper envelope, not measured peak; a single-chunk join may alias its element.',
 'capture_persistent_bootstrap_raw':['request_raw','binding_raw','materializer_source'],
 'after_prepare_external_raw':['new encoded history_raw alongside Memory history','result_raw','sequential journal read_bytes at final hashing','compact serialization encoded bytes plus text/newline overlap in heap'],
 'second_pass_raw':'Capture/writer one block <=1048576B; boundary comparison block plus retained slice <=2097152B. Persistent owner/index, outputs, bootstrap copies remain separate.',
 'source_correctness_facts':['Same prepared tuple used by writer materialize','No extra provider summary/accounting call added by summary validator','Original and expanded summary checks use separate authenticated per-path sizes','Failure poison can retain derived whole and reservation; no GC release assumed'],
 'allocation_ledger_separation':['physical selected raw bytes and per-leaf/count caps','provider exact P+I+W+D model','external live raw bytes and serialization','parsed objects, namespaces, tuples and actual guarded process RSS'],
 'required_before_concrete_admission':['actual source/stat census SC with all per-leaf sizes','exact generated history and binding encodings','concrete capture source and reviewed terminal protocol','full later U/K/R source/control closure and exact sizes','exact bootstrap/control raw copies by phase','metadata/text/namespace/reference heap and preserved actual resource enforcement'],
 'actual_payload_or_provider_execution':False,'all_final_additions_counted':False,'hard_python_heap_or_RSS_bound_proved':False,'complete_final_phase_budget_proved':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(OUT/'phase-ledger.json',ledger);read(OUT/'phase-ledger.json')
report={'schema':'promotion_v13_role_static_contract_independent_source_review_v1','reviewer':'/root/phase_admission','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],'selected_contract':ref(contract_path),'retained_superseded_contract':ref(D/'role-static-contract-v1/contract.json'),'checked_files':dict(sorted(checked.items())),'check_count':len(checks),'checks':checks,'review_scope':'Selected role contract and held source phase relationships, no operational preparation or payload observations.','phase_ledger':ref(OUT/'phase-ledger.json'),'contract_nested_map_expansion_performed':False,'final_concrete_sources_checked':False,'current_physical_census_checked':False,'all_later_controls_counted':False,'complete_final_phase_budget_proved':False,'hard_python_heap_or_RSS_bound_proved':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(OUT/'review.json',report)
print(json.dumps({'source_review':str(OUT/'review.json'),'sha256':hashlib.sha256((OUT/'review.json').read_bytes()).hexdigest(),'checks':len(checks),'checked_files':len(checked),'final_phase_admitted':False,'full_port_complete':False},sort_keys=True))
