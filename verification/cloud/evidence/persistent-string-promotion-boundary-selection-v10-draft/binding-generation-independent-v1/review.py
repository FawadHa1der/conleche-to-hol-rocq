"""Independent exact source-record rederivation; no operational consumer or issuance."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';D=E/'persistent-string-promotion-boundary-selection-v10-draft';G=D/'binding-generation-v1';O=Path(__file__).parent
RECEIPT='/workspace/.proof-native/hol-remaining100-success-portable-jobs-v1/20261210T193131-f8900a0be951401b86b5876538ddcc53/receipt.json';RECEIPT_SHA='44dd063a918cc1e5935c83691cf2aff100ac5c40d34c3f5d51041d56856aafb9'
checked={};checks=[]
def need(value,label):
 assert value,label
 checks.append(label)
def read(path,h=None,size=None):
 p=Path(path);need(p.is_relative_to(C)or(str(p)==RECEIPT and h==RECEIPT_SHA),'finite source/metadata domain '+p.name)
 raw=p.read_bytes();actual=hashlib.sha256(raw).hexdigest()
 need(len(raw)<=32*2**20 and (h is None or actual==h),'exact bounded source/metadata '+p.name)
 need(size is None or len(raw)==size,'declared source/metadata byte size '+p.name)
 checked[str(p)]=actual;return raw
def refdoc(ref):return json.loads(read(ref['path'],ref['sha256'],ref.get('bytes')))
generation_raw=read(G/'source-generation.json','ca9da00718622cf2e3540e99060fc43cca1f9c3cd0b948640515e8b5bdebd67a')
generation=json.loads(generation_raw)
need(generation['schema']=='promotion_v13_root_source_binding_generation_v1'and generation['issuer']=='root','exact root source-generation schema')
need(generation['source_draft_binding_and_companion_written']is True,'generation reports held source records only')
need(all(generation[k]is False for k in ['actual_operational_prepared_history_written','actual_materializer_or_provider_executed','current_payload_hashes_verified','current_process_absence_observed','root_history_issued','complete_final_phase_budget_admitted','execution_authorization','proof_acceptance','full_port_complete']),'generation grants no runtime/current-observation authority')
source=generation['source'];need(source['sha256']=='0f5c407a4c312bb797f82dda7c1b4bd2790abaf0199d24da3a8c5558713f7a58','exact reviewed binder02 source')
root=refdoc(generation['source_root_review']);peer=refdoc(generation['source_peer_review'])
need(root['source']==peer['source']==source and root['independent_source_review']==generation['source_peer_review'],'root/peer exact binder source join')
for r in [root,peer]:
 need(r['source_review_passed']is True and r['blocking_findings']==[]and r['checked_files'][source['path']]==source['sha256'],'source clearances pass and bind exact implementation')
 need(all(r[k]is False for k in ['execution_authorization','proof_acceptance','full_port_complete']),'source clearance no operational authority')
buffers={p:read(p,h)for p,h in generation['checked_source_metadata'].items()}
need(sum(map(len,buffers.values()))==generation['source_metadata_buffer_bytes']==14932238,'exact producer source metadata buffer census')
ns={'__name__':'_independent_pure_binding_source_rederivation','__file__':source['path']}
exec(compile(buffers[source['path']],source['path'],'exec',dont_inherit=True,optimize=0),ns)
outputs=generation['outputs'];params=refdoc(outputs['parameters'])
need(params['source_observation']==generation['root_source_observation'],'exact recorded root observation descriptor')
obs=refdoc(params['source_observation'])
need(obs['source_observation_checked']is True and obs['blocking_findings']==[],'root source observation passed with no blockers')
need(ns['utc'](obs['recorded_utc'])<=ns['utc'](params['recorded_utc'])<=ns['utc'](generation['recorded_utc']),'recorded parameters follow root observation and precede generation record')
rebound,recompanion,reconservation=ns['build_records'](params,buffers)
bound=read(outputs['binding']['path'],outputs['binding']['sha256'],outputs['binding']['bytes'])
companion=read(outputs['history_selection']['path'],outputs['history_selection']['sha256'],outputs['history_selection']['bytes'])
conservation=read(outputs['pure_conservation']['path'],outputs['pure_conservation']['sha256'],outputs['pure_conservation']['bytes'])
need(rebound==bound and recompanion==companion,'both entire stored draft byte sequences independently reproduced')
need(ns['encode'](reconservation)==conservation,'entire stored pure-conservation byte sequence independently reproduced')
binding=json.loads(bound);support=json.loads(companion);base=json.loads(buffers[ns['FIXED']['base']['path']]);old=json.loads(buffers[ns['FIXED']['old_history']['path']]);prefix=json.loads(buffers[ns['FIXED']['prefix']['path']]);vectors=json.loads(buffers[ns['FIXED']['vectors']['path']])
changed={'recorded_utc','input_refs','post_disposition_jobs','all_known_control_pids','archive_representation'}
need(len(binding)==17 and set(binding)==set(base)and {k for k in binding if not ns['same'](binding[k],base[k])}==changed,'exact5/17 binding-field change')
decl=json.loads(buffers[obs['declaration']['path']]);census=json.loads(buffers[obs['stat_census']['path']])
need(binding['input_refs']==decl['input_refs']and len(binding['input_refs'])==15714,'exact initial SC copied without new leaves')
need(sum(row['size']for row in census['rows'].values())==1879111469==reconservation['physical_bytes_stat_only'],'stat-only source byte census unchanged')
need(binding['post_disposition_jobs']==prefix['jobs']and len(prefix['jobs'])==13 and prefix['jobs'][:11]==base['post_disposition_jobs'],'exact13 jobs and prior11 identical')
need([j['session_id']for j in prefix['jobs']]==[72360,87689,35992,None,46479,73700,64642,70628,20696,42707,46293,48634,87576],'genuine null and ordered session vector preserved')
need(support['leaders']==vectors['leaders']and len(support['leaders'])==704 and support['leaders'][:585]==old['leaders'],'exact704 leaders preserving prior585')
need(binding['all_known_control_pids']==support['control_pids']==vectors['required_absent_pids']and len(support['control_pids'])==68,'exact68 recorded controls')
whole=base['archive_representation']['whole'];parts=json.loads(buffers[ns['FIXED']['parts']['path']])['parts'];receipt=json.loads(buffers[ns['FIXED']['decoder_receipt']['path']])
normal=[{'path':ns['FIXED']['parts']['path'].rsplit('/',1)[0]+'/'+part['name'],'sha256':part['sha256'],'bytes':part['bytes']}for part in parts]
need(binding['archive_representation']=={'mode':'parts','whole':whole,'parts':normal}and [p['bytes']for p in normal]==[50331648,50331648,49558822],'exact normalized three-part selection and unchanged whole')
need(whole['path']not in binding['input_refs']and all(receipt['outputs'][p['path']]==binding['input_refs'][p['path']]==p['sha256']and census['rows'][p['path']]['size']==p['bytes']for p in normal),'part provenance/hash/size joins and no selected whole')
need(support['binding']=={k:outputs['binding'][k]for k in ['path','sha256']}and support['source_observation']==params['source_observation'],'companion binds exact actual held source record and observation')
need(prefix['all_jobs_since_disposition_listed']is False and all(support[k]is False for k in ['root_history_issued','complete_for_future_admission','future_prepared_history_same_hash_as_support_claimed','actual_prepare_executed','selected_payload_contents_read','current_process_absence_observed','execution_authorization','proof_acceptance','full_port_complete']),'source prefix and companion retain false runtime/history authority')
generator_raw=read(generation['generator']['path'],generation['generator']['sha256'])
terminal=json.loads(read(G/'tool-return.json'));actual=terminal['result'];stdout=json.loads(actual['output'])
need(terminal['tool']=='exec_command'and actual['chunk_id']=='21a272'and actual['exit_code']==0 and 'session_id'not in actual,'retained actual source-generator return is completed exit0')
need(stdout['source_generation']=={'path':str(G/'source-generation.json'),'sha256':hashlib.sha256(generation_raw).hexdigest(),'bytes':len(generation_raw)},'actual stdout binds exact source-generation record')
need(stdout['binding']==outputs['binding']and stdout['history_selection']==outputs['history_selection']and stdout['input_count']==15714 and stdout['physical_bytes_stat_only']==1879111469,'actual stdout binds both exact source drafts/census')
need(stdout['runtime_admission']is stdout['full_port_complete']is False,'actual source return claims no runtime/full acceptance')
record={'schema':'promotion_v13_binding_generation_independent_source_record_review_v1','reviewer':'/root/phase_admission/raw_lifetimes','source_generation_review_passed':True,'blocking_findings':[],'generation':{'path':str(G/'source-generation.json'),'sha256':hashlib.sha256(generation_raw).hexdigest()},'source':source,'outputs':outputs,'checked_files':dict(sorted(checked.items())),'check_count':len(checks),'checks':checks,'entire_stored_binding_and_companion_bytes_reproduced':True,'entire_pure_conservation_bytes_reproduced':True,'root_parameters_reused_without_new_timestamp':True,'recorded_root_completeness_assertion_reused_without_new_history_assertion':True,'actual_source_generator_return_verified':'21a272 exit0; exact generation and output descriptor joins','scope':'Exact existing held source records and source metadata only; pure reviewed build_records recomputed in memory. No operational history, source capture, provider, archive decode, process scan, payload hash/stat or new source target placement.','initial_selected_count':15714,'physical_bytes_stat_only':1879111469,'jobs':13,'leaders':704,'controls':68,'actual_operational_prepared_history_written':False,'new_binding_or_companion_written':False,'current_payload_contents_read_or_statted':False,'current_process_absence_observed':False,'complete_phase_budget_admitted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(O/'review.json').open('x')as out:json.dump(record,out,sort_keys=True,indent=2);out.write('\n')
print(json.dumps({'checks':len(checks),'checked_files':len(checked),'review_sha256':hashlib.sha256((O/'review.json').read_bytes()).hexdigest(),'both_source_drafts_byte_identical':True,'source_generation_review_passed':True,'new_binding_or_companion_written':False,'full_port_complete':False},sort_keys=True))
