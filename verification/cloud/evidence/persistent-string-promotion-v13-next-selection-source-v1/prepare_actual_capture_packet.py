"""Held capture packet parameters and finite reader map, without build_packet."""
import hashlib,json
from pathlib import Path
O=Path(__file__).parent.resolve();OUT=O/'capture-packet-held-v1';C=O.parent.parent;E=C/'evidence';D=E/'persistent-string-promotion-boundary-selection-v11-draft'
source=O/'build.draft03.py';raw=source.read_bytes();assert hashlib.sha256(raw).hexdigest()=='087c1d68b99a85766c0a03f0abae0d74f4e6f92575b2f3df120d132851fd9903'
n={'__name__':'_capture_metadata_enumeration_only'};exec(compile(raw,str(source),'exec'),n)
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
module={'path':str(D/'capture-packet-source-v1/build.draft02.py'),'sha256':'7b40531d5445c4c939c22c758629506cfa33a8642daa57c6db42ce89bcc7e4b3'}
generation_ref={'path':str(D/'binding-generation-v1/source-generation.json'),'sha256':'3096f6fa23c7f533bcd0a9496c1b29fcae73d987f99fbd6a87502a78c114986a'}
builder_generation_ref={'path':str(E/'persistent-string-promotion-v13-next-selection-root-capture-builder-v1/source-generation.json'),'sha256':'418b07ae4092dcda45a1985cd731bcbe4a177643a6ca0d17d57730e7e135c176'}
generation=doc(generation_ref);builder_generation=doc(builder_generation_ref);module_raw=read(module)
assert builder_generation['actual_placed_source']==module
fixed=n['assigned'](module_raw,'FIXED');baselines=n['assigned'](module_raw,'BASELINES')
assert len(fixed)==15 and len(baselines)==6 and fixed['binder']==generation['source']
params={'schema':'promotion_v13_held_capture_packet_parameters_v1','source_observation':generation['conservation']['source_observation'],'binding':generation['actual_binding'],'selected_history':generation['actual_history_selection'],'binding_builder_root_review':generation['root_source_clearance'],**n['FALSE']}
assert params['source_observation']=={'path':str(C/'persistent-string-promotion-v13-initial-selection-root-source-observation-v2.json'),'sha256':'cd947d91156cddb0285a224c1f3aad158cce0080615550627464a5abd1b606ed'}
assert params['binding']['sha256']=='77419c40ae666bcf0864a5d138fe36d1bae08aa4ea6b9ba9f1bb8b0e89796011'and params['selected_history']['sha256']=='856f935f25a1df8543a539df8fb6598a661847c9a7f25d5e9b51be06ba18caa7'
inputs={};origins={}
def add(ref,label):
 p,h=ref['path'],ref['sha256'];assert p not in inputs or inputs[p]==h;inputs[p]=h;origins.setdefault(p,[]).append(label)
for name,ref in fixed.items():add(ref,'capture_packet.FIXED.'+name)
for name,ref in baselines.items():add(ref,'capture_packet.BASELINES.'+name)
observation=doc(params['source_observation']);add(params['source_observation'],'source_observation')
for name in ('provenance','configuration','declaration','stat_census','driver_root_source_review','independent_source_review'):
 ref=observation[name];assert observation['checked_files'][ref['path']]==ref['sha256'];add(ref,'binder.source_observation.'+name)
binder_raw=read(fixed['binder']);binder_fixed=n['assigned'](binder_raw,'FIXED');assert len(binder_fixed)==9
for name,ref in binder_fixed.items():add(ref,'binder.FIXED.'+name)
for name in ('binding','selected_history','binding_builder_root_review'):add(params[name],'capture_packet.parameters.'+name)
known=doc(fixed['known_parameters'])
for name in ('materializer','materializer_root_review','materializer_peer_review','summary_root_review','summary_peer_review'):add(known['dependencies'][name],'capture_packet.dependencies.'+name)
assert len(inputs)==45
for p,h in inputs.items():read({'path':p,'sha256':h})
total=sum(sizes[p]for p in inputs);assert total<=128*2**20
root=doc(params['binding_builder_root_review']);peer=doc(fixed['binder_peer'])
assert root['independent_source_review']==fixed['binder_peer']and root['checked_files'][fixed['binder']['path']]==fixed['binder']['sha256']and peer['checked_files'][fixed['binder']['path']]==fixed['binder']['sha256']
for record in(root,peer):assert record['source_review_passed']is True and record['blocking_findings']==[]and all(record[k]is False for k in n['FALSE'])
binding=doc(params['binding']);history=doc(params['selected_history'])
assert len(binding['input_refs'])==15721 and history['binding']==params['binding']and history['source_observation']==params['source_observation']
OUT.mkdir()
outputs={}
outputs['parameters']=put('parameters.json',params)
outputs['required_metadata']=put('metadata.json',{'schema':'promotion_v13_retry_capture_packet_required_metadata_v1','module_source':module,'module_source_is_separately_authenticated':True,'input_refs':dict(sorted(inputs.items())),'origins':{p:origins[p]for p in sorted(origins)},'file_count':len(inputs),'metadata_bytes':total,'largest_metadata_leaf_bytes':max(sizes[p]for p in inputs),'entry_point':'build_packet(parameters, authenticated_metadata)','concrete_module_source_clearance_still_required':True,'late_generated_core2_buffers':'The builder synthesizes capture source, command template, terminal contract, and acceptance contract in held memory, then adds them to the supplied metadata for core2. Existing binding/history bytes are already in this45-file map. No future descriptor is supplied here.','build_packet_executed':False,'actual_target_writes':False,**n['FALSE']})
report=put('enumeration.json',{'schema':'promotion_v13_retry_actual_capture_packet_held_enumeration_v1','source':module,'builder_generation':builder_generation_ref,'binding_generation':generation_ref,'outputs':outputs,'checked_metadata':dict(sorted(checked.items())),'metadata_sizes':dict(sorted(sizes.items())),'source_graph_input_count':45,'source_graph_scope':'Exact direct m.raw/doc inputs plus nested binder source_observation/history/representation metadata; no implicit descriptor recursion. Core2 receives four generated held buffers and the existing binding/history.','source_or_packet_builder_executed':False,'capture_or_prepare_executed':False,'selected_payload_contents_read':False,'payload_stat_performed':False,'actual_target_writes':False,**n['FALSE']})
print(json.dumps({'report':report,'outputs':outputs,'required_metadata_count':45,'required_metadata_bytes':total,'actual_target_writes':False},sort_keys=True))
