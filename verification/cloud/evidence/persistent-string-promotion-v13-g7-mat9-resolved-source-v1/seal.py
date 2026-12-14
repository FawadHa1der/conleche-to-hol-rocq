import hashlib,json
from pathlib import Path
O=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v13-g7-mat9-resolved-source-v1')
NAMES=('resolve-and-hold.py','parameters.resolved.json','metadata-inputs.json','pure-derivation.json','materialize_boundary.held.py','resolution.json','tool-return.json','propose-review-maps.py','review-map-proposal.json','review-map-tool-return.json','README.md','seal.py')
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p):
 with open(p,'rb')as f:b=f.read(16*2**20+1)
 assert len(b)<=16*2**20
 return b
def ref(p):return {'path':str(p),'sha256':sha(read(p))}
resolution=json.loads(read(O/'resolution.json'));proposal=json.loads(read(O/'review-map-proposal.json'))
pins={}
for table in (resolution['bounded_read_metadata'],proposal['offline_audit_pins']):
 for p,row in table.items():
  assert p not in pins or pins[p]==row['sha256']
  b=read(p);assert sha(b)==row['sha256']and len(b)==row['bytes'];pins[p]=row['sha256']
for name in NAMES:pins[str(O/name)]=sha(read(O/name))
peer=O/'independent-v1/review.json';ph='2a13f37f3f0b1683391b8aae375a2169aa30e6e99fcde7003817faa36bfb4a67'
assert sha(read(peer))==ph;pins[str(peer)]=ph
own=[str(O/n)for n in NAMES]
flags={'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
held=ref(O/'materialize_boundary.held.py')
manifest={'schema':'promotion_v13_g7_mat9_resolved_source_manifest_v1','source_only':True,'held_source':held,'selected_builder':resolution['builder'],
 'checked_files':{held['path']:held['sha256']},'offline_audit_checked_files':dict(sorted((p,h)for p,h in pins.items()if p!=held['path'])),
 'resolution':ref(O/'resolution.json'),'review_map_proposal':ref(O/'review-map-proposal.json'),'independent_concrete_review':{'path':str(peer),'sha256':ph},
 'own_packet_allowlist':own,'no_operational_source_executed':True,'new_source_maps_are_proposed_only':True,**flags}
def write(name,value):
 b=(json.dumps(value,sort_keys=True,indent=2)+'\n').encode();p=O/name
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':sha(b),'bytes':len(b)}
m=write('source-manifest.json',manifest)
freeze={'schema':'promotion_v13_g7_mat9_resolved_source_freeze_v1','source_manifest':m,'held_source':held,'offline_pin_count':len(manifest['offline_audit_checked_files']),
 'own_packet_allowlist':own+[str(O/n)for n in ('source-manifest.json','freeze.json','seal-tool-return.json')],
 'actual_target_written_by_this_author':False,'source_only':True,**flags}
f=write('freeze.json',freeze)
print(json.dumps({'manifest':m,'freeze':f,'own_allowlist_count':len(freeze['own_packet_allowlist']),'offline_pins':len(manifest['offline_audit_checked_files']),**flags},sort_keys=True))
