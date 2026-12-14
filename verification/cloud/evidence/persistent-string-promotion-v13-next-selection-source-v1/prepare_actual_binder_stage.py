"""Enumerate held actual binder-stage metadata; no builder call or target write."""
import hashlib,json
from pathlib import Path
O=Path(__file__).parent.resolve();OUT=O/'binder-stage-held-v1';C=O.parent.parent;E=C/'evidence'
source=O/'build.draft03.py';raw=source.read_bytes();assert hashlib.sha256(raw).hexdigest()=='087c1d68b99a85766c0a03f0abae0d74f4e6f92575b2f3df120d132851fd9903'
n={'__name__':'_metadata_enumeration_only'};exec(compile(raw,str(source),'exec'),n)
checked={};sizes={}
def read(ref):
 p,h=ref['path'],ref['sha256']
 with Path(p).open('rb')as f:b=f.read(32*2**20+1)
 assert len(b)<=32*2**20 and hashlib.sha256(b).hexdigest()==h
 assert p not in checked or checked[p]==h
 checked[p]=h;sizes[p]=len(b);return b
def doc(ref):return n['strict'](read(ref))
def put(name,value):
 p=OUT/name;b=n['encode'](value)
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
generation_ref={'path':str(E/'persistent-string-promotion-v13-next-selection-root-driver-v1/source-generation.json'),'sha256':'a7029fe980ff3ce6e89d848b14ceb72e3ff38748c440d2eb681cfef12e5aa31e'}
observation_ref={'path':str(C/'persistent-string-promotion-v13-initial-selection-root-source-observation-v2.json'),'sha256':'cd947d91156cddb0285a224c1f3aad158cce0080615550627464a5abd1b606ed'}
generation=doc(generation_ref);observation=doc(observation_ref);driver_params=doc(generation['parameters'])
assert driver_params==generation['conservation']['parameters']
params={'schema':'promotion_v13_retry_binder_parameters_v1','driver_parameters':driver_params,'driver_root':observation['driver_root_source_review'],'driver_peer':observation['independent_source_review'],**n['FALSE']}
n['params'](params,'promotion_v13_retry_binder_parameters_v1',{'driver_parameters','driver_root','driver_peer'})
source_inputs=dict(generation['conservation']['checked_source_metadata'])
assert len(source_inputs)==14
for ref in [generation['actual_placed_source'],params['driver_root'],params['driver_peer'],n['FIXED']['binder']]:
 assert ref['path']not in source_inputs or source_inputs[ref['path']]==ref['sha256'];source_inputs[ref['path']]=ref['sha256']
assert len(source_inputs)==18
for p,h in source_inputs.items():read({'path':p,'sha256':h})
baseline=read(n['FIXED']['binder']);binding_fixed=n['assigned'](baseline,'FIXED');record_inputs={v['path']:v['sha256']for v in binding_fixed.values()}
assert len(record_inputs)==9
record_inputs[observation_ref['path']]=observation_ref['sha256']
for name in ('provenance','configuration','declaration','stat_census','driver_root_source_review','independent_source_review'):
 ref=observation[name];assert observation['checked_files'][ref['path']]==ref['sha256'];record_inputs[ref['path']]=ref['sha256']
config=doc(observation['configuration'])
for role in ('combined_source_root','combined_source_peer','materializer_root','materializer_peer'):
 ref=config['known_source_anchors'][role];record_inputs[ref['path']]=ref['sha256']
assert len(record_inputs)==20
for p,h in record_inputs.items():read({'path':p,'sha256':h})
for mapping in (source_inputs,record_inputs):assert sum(sizes[p]for p in mapping)<=128*2**20
pending={'schema':'promotion_v13_held_binding_parameters_v1','source_observation':observation_ref,'recorded_utc':None,'root_confirms_complete_serial_history':None,'prefix':binding_fixed['prefix'],**n['FALSE']}
OUT.mkdir()
outputs={}
outputs['binder_source_parameters']=put('binder-source-parameters.json',params)
outputs['binder_source_metadata']=put('binder-source-metadata.json',{'schema':'promotion_v13_retry_binder_source_required_metadata_v1','input_refs':dict(sorted(source_inputs.items())),'file_count':len(source_inputs),'metadata_bytes':sum(sizes[p]for p in source_inputs),'module_source':{'path':str(source),'sha256':hashlib.sha256(raw).hexdigest()},'module_source_is_separately_authenticated':True,'build_binder_executed':False,'actual_target_writes':False,**n['FALSE']})
outputs['binding_parameters_pending']=put('binding-parameters.pending.json',pending)
outputs['binding_records_metadata']=put('binding-records-metadata.json',{'schema':'promotion_v13_retry_binding_records_required_metadata_v1','input_refs':dict(sorted(record_inputs.items())),'file_count':len(record_inputs),'metadata_bytes':sum(sizes[p]for p in record_inputs),'source_observation':observation_ref,'generated_binder_source_and_clearances_still_required':True,'entry_point':'build_records(parameters, authenticated_metadata)','pending_root_fields':['recorded_utc','root_confirms_complete_serial_history'],'build_records_executed':False,'actual_binding_written':False,**n['FALSE']})
report=put('enumeration.json',{'schema':'promotion_v13_retry_actual_binder_stage_held_enumeration_v1','driver_generation':generation_ref,'source_observation':observation_ref,'outputs':outputs,'checked_metadata':dict(sorted(checked.items())),'metadata_sizes':dict(sorted(sizes.items())),'source_builder_required_count':18,'binding_records_required_count':20,'binding_timestamp_unset':True,'root_history_completeness_assertion_unset':True,'consumer_or_source_builder_executed':False,'selected_payload_contents_read':False,'payload_stat_performed':False,'actual_target_writes':False,**n['FALSE']})
print(json.dumps({'report':report,'outputs':outputs,'source_metadata_count':18,'binding_metadata_count':20,'root_issuance_fields_unset':True,'actual_target_writes':False},sort_keys=True))
