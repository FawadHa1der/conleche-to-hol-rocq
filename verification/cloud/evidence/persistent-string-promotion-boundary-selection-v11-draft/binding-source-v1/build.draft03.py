"""Pure proposed V10 binding/companion builder. No I/O, clock, provider or issuance."""
import copy,datetime,hashlib,json,math,re
from pathlib import PurePosixPath

R='/workspace/conleche-to-hol-rocq';C=R+'/verification/cloud';E=C+'/evidence';D='/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v11-draft'
FIXED={
 'base':{'path':E+'/persistent-string-promotion-boundary-selection-v9-draft/boundary-bindings.draft.json','sha256':'d875bcbf2c147a3a46d56ae32d0adefe74420822318807b63e8406d0728c1448'},
 'old_history':{'path':E+'/persistent-string-promotion-boundary-selection-v9-draft/history-selection.json','sha256':'d69aaa3ab42f600473dfd6dfee74bf1e6fa7a44ece6f68ee3a1a5b11c7d8cff4'},
 'prefix':{'path':E+'/persistent-string-promotion-generation7-completed-history-prefix-v1/history.json','sha256':'ca3a3e78aeed9f9671a38960ca34c1e8c4f5455c1eb7a43d1dfe0dde36fc32e5'},
 'vectors':{'path':E+'/persistent-string-promotion-generation7-completed-history-prefix-v1/vectors.json','sha256':'4bd2207bab32d35e28e47b6a5f96233cf98148705deeaf7a2a6f6fb4d7055525'},
 'prefix_peer':{'path':E+'/persistent-string-promotion-generation7-completed-history-prefix-independent-v1/review.json','sha256':'9b1a2ed6aade500ad5a46aa82bfe1a371df6b1fb1f3dae68f9196ecc60d2240c'},
 'parts':{'path':E+'/hol-remaining100-success-portable-parts-v1/parts-manifest.json','sha256':'e6319047e16c795e31e86c79cc17b5b8bbe233a7c618821f8a842b2e29b473ed'},
 'verification':{'path':E+'/hol-remaining100-success-portable-parts-v1/independent-verification.json','sha256':'b35dfd0504a8f86d0b3282ed771ef7e7ae62f0d783b17dcc1883d3d0c36b63a3'},
 'preservation':{'path':E+'/hol-remaining100-success-preserved-v1/archive-manifest.json','sha256':'4f4a68b50ce85093d1b0b03f9b179d32e934850388de91e1eab919be11e650b2'},
 'decoder_receipt':{'path':'/workspace/.proof-native/hol-remaining100-success-portable-jobs-v1/20261210T193131-f8900a0be951401b86b5876538ddcc53/receipt.json','sha256':'44dd063a918cc1e5935c83691cf2aff100ac5c40d34c3f5d51041d56856aafb9'},
}
DRIVER={'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v11-draft/selection-resolution-source-v1/resolve.draft04.py', 'sha256': '780033058be9a5faf693717368a776219128c70451ef03b721004fde85845c0d'}
SESSIONS=[72360,87689,35992,None,46479,73700,64642,70628,20696,42707,46293,48634,87576]
FALSE={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
BINDING_FIELDS=set('schema issuer recorded_utc input_refs auditor_bundle post_disposition_jobs all_jobs_since_disposition_listed all_command_receipts_listed all_known_control_pids preservation_session verification_session preservation_manifest verification_result parts_manifest archive_representation proof_acceptance full_port_complete'.split())
CHANGED={'recorded_utc','input_refs','post_disposition_jobs','all_known_control_pids','archive_representation'}
MAX_METADATA_LEAF=32*2**20;MAX_METADATA_TOTAL=128*2**20
def need(value,message):
 if not value:raise ValueError(message)
def sha(raw):return hashlib.sha256(raw).hexdigest()
def same(a,b):
 if type(a)is not type(b):return False
 if type(a)is dict:return a.keys()==b.keys()and all(same(a[k],b[k])for k in a)
 if type(a)is list:return len(a)==len(b)and all(same(x,y)for x,y in zip(a,b))
 return a==b
def descriptor(value):
 need(type(value)is dict and set(value)=={'path','sha256'},'exact descriptor')
 p,h=value['path'],value['sha256']
 need(type(p)is str and 1<len(p)<=4096 and p.startswith('/')and chr(0)not in p and chr(92)not in p and str(PurePosixPath(p))==p and '..'not in PurePosixPath(p).parts,'canonical absolute path')
 need(type(h)is str and re.fullmatch('[0-9a-f]{64}',h)is not None,'complete SHA256')
 return p,h
def pairs(items):
 out={}
 for k,v in items:need(type(k)is str and k not in out,'unique JSON keys');out[k]=v
 return out
def finite_float(text):
 v=float(text);need(math.isfinite(v),'finite JSON');return v
def strict(raw):return json.loads(raw,object_pairs_hook=pairs,parse_float=finite_float,parse_constant=lambda x:(_ for _ in ()).throw(ValueError('finite JSON')))
def encode(value):
 raw=(json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode();need(len(raw)<=MAX_METADATA_LEAF,'bounded generated source metadata');return raw
def utc(value):
 need(type(value)is str,'explicit UTC text');p=datetime.datetime.fromisoformat(value.replace('Z','+00:00'))
 need(p.tzinfo is not None and p.utcoffset()==datetime.timedelta(0),'explicit zero-offset UTC');return p
def integer(value,minimum=0):need(type(value)is int and value>=minimum,'primitive bounded count or size');return value

class AuthenticatedMetadata:
 def __init__(self,raws):
  need(type(raws)is dict and all(type(p)is str and type(b)is bytes and len(b)<=MAX_METADATA_LEAF for p,b in raws.items()),'bounded immutable source metadata buffers')
  need(sum(map(len,raws.values()))<=MAX_METADATA_TOTAL,'bounded complete source metadata buffers')
  self.raws=raws;self.checked={}
 def raw(self,ref):
  p,h=descriptor(ref);need(p in self.raws,'explicit metadata buffer available')
  raw=self.raws[p];need(sha(raw)==h,'exact authenticated metadata SHA256')
  need(p not in self.checked or self.checked[p]==h,'one hash per authenticated metadata path');self.checked[p]=h;return raw
 def doc(self,ref):return strict(self.raw(ref))

def source_observation(m,ref):
 obs=m.doc(ref)
 need(obs['schema']=='promotion_v13_initial_selection_root_source_observation_v1'and obs['issuer']=='root'and obs['source_observation_checked']is True,'explicit root source-only observation')
 need(type(obs['blocking_findings'])is list and obs['blocking_findings']==[],'root source observation has no blocking findings')
 need(all(obs[k]is False for k in ('payload_hashes_reverified','runtime_admission',*FALSE)),'source observation grants no payload or runtime authority')
 names=('provenance','configuration','declaration','stat_census','driver_root_source_review','independent_source_review')
 docs={}
 for name in names:
  value=obs[name];p,h=descriptor(value)
  need(obs['checked_files'].get(p)==h,'root observation binds exact '+name);docs[name]=m.doc(value)
 provenance,config,decl,census=map(docs.get,('provenance','configuration','declaration','stat_census'))
 need(provenance['schema']=='promotion_v13_source_resolution_observation_v1'and provenance['driver']==DRIVER,'exact source driver provenance')
 for name,file in [('configuration','configuration.resolved.json'),('declaration','declaration.json'),('stat_census','stat-census.json')]:
  need(provenance['outputs'][file]==obs[name],'provenance output SHA join '+name)
 need(provenance['selection_exactly_as_returned_by_reviewed_planner']is True and provenance['source_and_config_provenance_do_not_select_themselves']is True,'exact acyclic planner result')
 need(all(provenance[k]is False for k in ('concrete_runtime_binding_emitted','complete_phase_budget_admitted','physical_identity_or_current_absence_accepted','generated_history_or_binding_timestamp_emitted',*FALSE)),'source provenance grants no operational authority')
 root,peer=docs['driver_root_source_review'],docs['independent_source_review']
 need(root['issuer']=='root'and root['independent_source_review']==obs['independent_source_review'],'root/peer driver join')
 for review in (root,peer):
  need(review['source_review_passed']is True and review['blocking_findings']==[]and review['checked_files'].get(DRIVER['path'])==DRIVER['sha256'],'exact driver source clearance')
  need(all(review[k]is False for k in FALSE),'driver source clearance grants no execution or proof authority')
 need(config['schema']=='persistent_string_promotion_selection_v10_held_configuration_v1','resolved V10 configuration')
 need(decl['schema']=='promotion_v13_initial_physical_selection_declaration_v1'and census['schema']=='promotion_v13_source_resolution_advisory_stat_census_v1','exact declaration and stat schemas')
 pins=decl['input_refs'];rows=census['rows']
 need(type(pins)is dict and 0<len(pins)<16384 and type(rows)is dict and set(rows)==set(pins),'exact complete original declared census domain')
 total=0;largest=0;envelope=0
 for p,h in sorted(pins.items()):
  descriptor({'path':p,'sha256':h});row=rows[p];size=integer(row['size'])
  need(row['declared_sha256']==h and row['lstat_snapshot']['size']==size,'census path/hash/size declaration relation')
  need(size<=256*2**20,'unchanged physical leaf cap')
  envelope=max(envelope,total+2*size);total+=size;largest=max(largest,size)
 need(total<=2*2**30 and total<=1947615720,'physical and necessary provider initial-map caps; later costs pending')
 need(integer(obs['input_count'],1)==len(pins)==integer(decl['file_count'],1)==integer(census['file_count'],1),'exact source-observed count')
 need(integer(obs['physical_bytes_stat_only'])==total==integer(census['physical_bytes'])and integer(census['largest_leaf_bytes'])==largest,'exact source-observed byte census')
 need(integer(census['sorted_first_pass_chunks_plus_join_raw_upper_envelope_bytes'])==envelope,'exact stat-derived raw upper envelope')
 need(all(census[k]is False for k in ('exact_selected_payload_hashes_verified','selected_nonmetadata_payload_contents_read','whole_map_identity_or_current_absence_accepted','generated_history_and_later_controls_counted','final_phase_budget_admitted','python_heap_or_rss_bound_proved','runtime_admission',*FALSE)),'census remains advisory')
 need(all(decl[k]is False for k in ('exact_payload_contents_hashed','payload_stat_census_performed','all_later_controls_counted','complete_phase_budget_admitted','concrete_runtime_binding_emitted',*FALSE)),'declaration remains source-only')
 need(decl['generated_history']is decl['binding_recorded_utc']is decl['physical_bytes']is None,'planner emits neither history nor binding time')
 for role,value in config['known_source_anchors'].items():need(pins.get(value['path'])==value['sha256'],'retained exact static anchor '+role)
 for role,value in config['pending_pre_selection_descriptors'].items():need(pins.get(value['path'])==value['sha256'],'retained resolved static anchor '+role)
 return obs,docs,pins,total

def derive_history(base,old,prefix,vectors,peer):
 need(set(base)==BINDING_FIELDS and base['schema']=='persistent_string_promotion_v8_boundary_bindings_v1'and base['issuer']=='root'and len(base['input_refs'])==13200,'fixed seventeen-field predecessor')
 need(base['all_jobs_since_disposition_listed']is base['all_command_receipts_listed']is True and base['proof_acceptance']is base['full_port_complete']is False,'fixed predecessor scope')
 need(old['binding']==FIXED['base']and old['leader_count']==585 and old['control_count']==59,'old companion binds predecessor and counts')
 need(prefix['issuer']=='source_candidate'and prefix['all_jobs_since_disposition_listed']is False and prefix['proof_acceptance']is prefix['full_port_complete']is False,'prefix source/incomplete flags unchanged')
 need(peer['source_metadata_review_passed']is True and peer['blocking_findings']==[]and peer['history']==FIXED['prefix']and peer['vectors']==FIXED['vectors'],'exact independent prefix clearance')
 need(peer['old11_jobs_unchanged']is True and peer['thirteen_completed_jobs_internally_complete']is True and peer['complete_for_future_admission']is False and peer['root_history_issued']is False,'independent prefix does not issue current history')
 jobs=prefix['jobs'];leaders=vectors['leaders'];controls=vectors['required_absent_pids']
 need(type(jobs)is list and len(jobs)==13 and same(jobs[:11],base['post_disposition_jobs']),'all eleven predecessor job records unchanged')
 need([j['session_id']for j in jobs]==SESSIONS and sum(j['session_id']is None for j in jobs)==1,'exact ordered13jobs with genuine null')
 need(type(leaders)is list and len(leaders)==704 and same(leaders[:585],old['leaders']),'all585 previous leaders preserved in704vector')
 need(vectors['history']==FIXED['prefix']and vectors['complete_for_future_admission']is False and vectors['current_process_absence_observed']is False,'vectors remain historical support only')
 need(type(controls)is list and all(type(x)is int and x>0 for x in controls)and controls==sorted(set(controls))and len(controls)==68,'exact sorted68positivecontrol vector')
 need(controls==prefix['all_known_control_pids']and set(base['all_known_control_pids'])<=set(controls)and 599 not in controls,'exact control union and preserved exec exclusion')
 need(peer['leader_count']==704 and peer['control_count']==68 and peer['included_sessions']==SESSIONS,'peer exact prefix census')
 return copy.deepcopy(jobs),copy.deepcopy(leaders),copy.deepcopy(controls)

def parts_representation(base,parts,verification,preservation,receipt,pins,rows):
 whole=base['archive_representation']['whole']
 need(base['archive_representation']=={'mode':'whole','whole':whole,'parts':[]},'fixed historical whole selection')
 need(whole==parts['original_archive']==preservation['archive'],'exact preserved whole descriptor identity')
 need(base['parts_manifest']==FIXED['parts']and base['verification_result']==FIXED['verification']and base['preservation_manifest']==FIXED['preservation'],'exact fixed representation controls')
 need(parts['schema']=='hol_remaining100_success_portable_parts_manifest_v1'and verification['schema']=='hol_remaining100_success_portable_independent_archive_verification_v1','exact part and verifier metadata schemas')
 need(parts['verification']=={'name':'independent-verification.json','sha256':FIXED['verification']['sha256']}and parts['producer_manifest']==FIXED['preservation'],'manifest verifier/producer joins')
 need(parts['binding']==verification['binding']and parts['producer_receipt']==verification['producer_receipt']and parts['producer_tool_collection']==verification['producer_tool_collection'],'same historical verification producer controls')
 for value in (parts,verification):
  need(value['original_archive_unchanged']is True and value['original42729_terminal_still_lost']is True,'retained historical caveats')
  need(all(value[k]is False for k in ('proof_acceptance','full_port_complete','kernel_executed','compiler_launch_authorized','usable_as_origin','original_parent_exit_reobserved','original_tool_terminal_collected','standalone_full_prior_evidence_closure')),'no new archive/proof authority')
 need(verification['single_gzip_crc_size_eof_and_no_trailing_member']is True and verification['every_tar_member_kind_metadata_and_payload_verified']is True,'exact prior archive verification metadata')
 before=verification['archive_before']
 need(same(before,verification['archive_after'])and before['path']==whole['path']and before['sha256']==whole['sha256']and before['size']==whole['bytes'],'same historically recorded whole identity')
 need(parts['concatenation']=={'bytes':whole['bytes'],'sha256':whole['sha256'],'materialized_combined_copy':False},'exact prior concatenation claim')
 need(type(parts['parts'])is list and len(parts['parts'])==3 and parts['part_target_bytes']==48*2**20 and parts['part_ceiling_bytes']==50*2**20,'fixed successful three-part shape')
 need(whole['path']not in pins,'whole is represented, not redundantly physically selected')
 normalized=[];total=0;out=str(PurePosixPath(FIXED['parts']['path']).parent)
 for index,part in enumerate(parts['parts']):
  need(type(part)is dict and set(part)=={'index','name','bytes','sha256'},'exact part row')
  size=min(48*2**20,whole['bytes']-total);name=parts['archive_name']+'.part-'+str(index).zfill(3);path=out+'/'+name
  need(type(part['index'])is int and part['index']==index and type(part['bytes'])is int and part['bytes']==size>0 and part['name']==name,'exact ordered part index/name/size')
  descriptor({'path':path,'sha256':part['sha256']})
  need(receipt['outputs'].get(path)==part['sha256']and pins.get(path)==part['sha256']and rows[path]['size']==size,'parts retained as exact decoder outputs and physical census leaves')
  normalized.append({'path':path,'sha256':part['sha256'],'bytes':size});total+=size
 need(total==150222118==whole['bytes'],'exact successful whole byte count')
 return {'mode':'parts','whole':copy.deepcopy(whole),'parts':normalized}

def build_records(parameters,authenticated_metadata):
 need(type(parameters)is dict and set(parameters)=={'schema','source_observation','recorded_utc','root_confirms_complete_serial_history','prefix',*FALSE},'closed held binding parameters')
 need(parameters['schema']=='promotion_v13_held_binding_parameters_v1'and all(parameters[k]is False for k in FALSE),'held source parameters grant no execution/proof authority')
 need(parameters['root_confirms_complete_serial_history']is True and parameters['prefix']==FIXED['prefix'],'explicit new root completeness assertion bound to prefix')
 stamp=utc(parameters['recorded_utc']);m=AuthenticatedMetadata(authenticated_metadata)
 fixed={k:m.doc(v)for k,v in FIXED.items()}
 obs,docs,pins,total=source_observation(m,parameters['source_observation'])
 base=fixed['base'];jobs,leaders,controls=derive_history(base,fixed['old_history'],fixed['prefix'],fixed['vectors'],fixed['prefix_peer'])
 need(jobs[1]['session_id']==87689 and jobs[1]['receipt_refs']==[FIXED['decoder_receipt']],'exact historical successful decoder receipt')
 representation=parts_representation(base,fixed['parts'],fixed['verification'],fixed['preservation'],fixed['decoder_receipt'],pins,docs['stat_census']['rows'])
 for value in (base,fixed['prefix'],fixed['prefix_peer'],docs['provenance'],docs['driver_root_source_review'],obs):
  need(utc(value['recorded_utc'])<=stamp,'explicit proposed binding timestamp follows completed source metadata')
 for role in ('combined_source_root','combined_source_peer','materializer_root','materializer_peer'):
  ref=docs['configuration']['known_source_anchors'][role];review=m.doc(ref)
  need(review['source_review_passed']is True and review['proof_acceptance']is review['full_port_complete']is False and utc(review['recorded_utc'])<=stamp,'current combined/MAT source clearance chronology')
 proposed=copy.deepcopy(base);proposed.update(recorded_utc=parameters['recorded_utc'],input_refs=copy.deepcopy(pins),post_disposition_jobs=jobs,all_known_control_pids=controls,archive_representation=representation)
 need(set(proposed)==BINDING_FIELDS and all(same(proposed[k],base[k])for k in BINDING_FIELDS-CHANGED),'all twelve other binding fields conserved')
 binding_raw=encode(proposed);binding_ref={'path':D+'/boundary-bindings.draft.json','sha256':sha(binding_raw)}
 companion={'schema':'persistent_string_promotion_v13_actual_history_metadata_selection_v1','binding':binding_ref,'source_history_support':FIXED['prefix'],'source_vectors_support':FIXED['vectors'],'source_peer':FIXED['prefix_peer'],'source_observation':parameters['source_observation'],'jobs':jobs,'leaders':leaders,'leader_count':704,'control_pids':controls,'control_count':68,'post_disposition_sessions':sorted(x for x in SESSIONS if x is not None),'null_session_retained':True,'prior_eleven_job_fields_preserved':True,'prior_585_leaders_preserved':True,'prefix_source_candidate_and_incomplete_flags_unchanged':True,'root_history_issued':False,'complete_for_future_admission':False,'future_prepared_history_same_hash_as_support_claimed':False,'checked_metadata_files':dict(sorted(m.checked.items())),'actual_prepare_executed':False,'selected_payload_contents_read':False,'current_process_absence_observed':False,**FALSE}
 companion_raw=encode(companion)
 report={'schema':'promotion_v13_held_binding_conservation_v1','source_observation':parameters['source_observation'],'binding':binding_ref,'history_selection':{'path':D+'/history-selection.json','sha256':sha(companion_raw)},'changed_binding_fields':sorted(CHANGED),'unchanged_binding_fields':sorted(BINDING_FIELDS-CHANGED),'input_count':len(pins),'physical_bytes_stat_only':total,'jobs':13,'leaders':704,'controls':68,'archive_representation_mode':'parts','original_successful_whole_descriptor_preserved':True,'archive_bytes_read_or_decoded':False,'physical_payload_hashes_reverified':False,'root_history_issued':False,'actual_binding_written':False,'runtime_admission':False,**FALSE}
 return binding_raw,companion_raw,report
