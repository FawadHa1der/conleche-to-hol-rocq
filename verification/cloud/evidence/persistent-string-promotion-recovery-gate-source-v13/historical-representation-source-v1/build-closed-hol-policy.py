"""Source/JSON-only additive policy authoring; no payload dereferences."""
import hashlib,json
from pathlib import Path
H=Path(__file__).parent;P=H.parent;E=P.parent;C=E.parent
def read(path,expected):
 raw=path.read_bytes();assert len(raw)<=16*2**20 and hashlib.sha256(raw).hexdigest()==expected
 return json.loads(raw)
def canon(v):return json.dumps(v,sort_keys=True,separators=(',',':'),allow_nan=False).encode()
policy=read(H/'fixed-policy.json','941e6ffd1ffec9e37ae9c1ec2bb4713dd1532971214f547ea3d6157f89becc55')
helperpath=P/'hol-callsite-authority-v1/helper-hol-authorities.json';helper=read(helperpath,'4c11813a1f35898bb770db109d538356feb9dacf264d09124e87bbe705f433e4')
matpath=P/'mat-hol-authority-census-v1/census.json';mat=read(matpath,'0b84530beecd214302f0f1abe0efe9b3ebdb25a35259d41f8ca7397d47591ce2')
hm=helper['map_context'];mm=next(v for v in mat['maps']if v['operation_tag']=='mat.portable_decoder_job.recipe_inputs')
def context(row,source,field,count,digest,authorities,phases):
 document=read(Path(source['path']),source['sha256']);mapping=document[field]
 assert len(mapping)==count and hashlib.sha256(canon(mapping)).hexdigest()==digest
 represented={p:h for p,h in mapping.items()if p in policy['whole_representations']}
 assert represented==row['represented_refs'] and len(represented)==1
 return {'source_record':source,'source_field':field,'logical_map_entry_count':count,'logical_map_canonical_sha256':digest,
 'represented_refs':represented,'source_authorities':authorities,'required_phases':phases}
helper_tag=hm['operation_tag'];mat_tag=mm['operation_tag']
policy['whole_map_contexts']={
 helper_tag:context(hm,hm['source_record'],hm['field'],hm['logical_count'],hm['logical_map_sha256'],
  [helper['helper_source'],hm['validator_source'],{'path':str(helperpath),'sha256':'4c11813a1f35898bb770db109d538356feb9dacf264d09124e87bbe705f433e4'}],
  ['materializer.prepare','materializer.validate','guard.validate']),
 mat_tag:context(mm,mm['source_ref'],mm['field'],mm['logical_map_count'],mm['logical_map_canonical_sha256'],
  [mat['baseline_materializer'],{'path':str(matpath),'sha256':'0b84530beecd214302f0f1abe0efe9b3ebdb25a35259d41f8ca7397d47591ce2'}],['materializer.prepare'])}
del policy['whole_witness_operation_tags']
policy['whole_representation_phase_coverage']={'all_fixed_wholes_authenticated_each_phase':True,'current_filesystem_identity_claimed':False,'map_visits_separate_from_part_authentication':True}
policy['fixed_post_replay']['source_authorities']=[helper['helper_source'],{'path':str(helperpath),'sha256':'4c11813a1f35898bb770db109d538356feb9dacf264d09124e87bbe705f433e4'}]
raw=(json.dumps(policy,indent=2,sort_keys=True)+'\n').encode();target=H/'fixed-policy-v2.json'
with target.open('xb')as out:out.write(raw)
print(json.dumps({'path':str(target),'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'whole_map_contexts':list(policy['whole_map_contexts']),'full_port_complete':False},sort_keys=True))
