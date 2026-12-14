"""Finite seal after the separately supplied actual independent review digest."""
import hashlib,json,re,sys
from pathlib import Path
O=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v13-g7-mat9-peer-held-v1')
NAMES=('assemble-held.py','assemble-held-v2.py','attempt01-tool-return.json','independent-review.held.json','assembly.json','tool-return.json','README.md','seal.py')
assert len(sys.argv)==2 and re.fullmatch('[0-9a-f]{64}',sys.argv[1])
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p):
 with open(p,'rb')as f:b=f.read(16*2**20+1)
 assert len(b)<=16*2**20
 return b
def ref(p):return {'path':str(p),'sha256':sha(read(p))}
assembly=json.loads(read(O/'assembly.json'));held=ref(O/'independent-review.held.json')
assert held['sha256']=='87f814af40d7cfe94dc81173d97bccdc24c813fa3b1c80ede6dc0563f0415149'
pins={}
for p,row in assembly['bounded_metadata_reads'].items():
 b=read(p);assert sha(b)==row['sha256'] and len(b)==row['bytes'];pins[p]=row['sha256']
for n in NAMES:pins[str(O/n)]=sha(read(O/n))
peer=O/'independent-v1/review.json';assert sha(read(peer))==sys.argv[1];pins[str(peer)]=sys.argv[1]
own=[str(O/n)for n in NAMES];flags={'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
manifest={'schema':'promotion_v13_g7_mat9_held_peer_source_manifest_v1','source_only':True,'held_record':held,
 'checked_files':{held['path']:held['sha256']},'offline_audit_checked_files':dict(sorted((p,h)for p,h in pins.items()if p!=held['path'])),
 'independent_held_record_review':{'path':str(peer),'sha256':sys.argv[1]},'assembly':ref(O/'assembly.json'),'selected_assembler':ref(O/'assemble-held-v2.py'),
 'canonical_record_written':False,'own_packet_allowlist':own,**flags}
def write(n,o):
 b=(json.dumps(o,sort_keys=True,indent=2)+'\n').encode();p=O/n
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':sha(b),'bytes':len(b)}
m=write('source-manifest.json',manifest)
freeze={'schema':'promotion_v13_g7_mat9_held_peer_freeze_v1','source_manifest':m,'held_record':held,
 'own_packet_allowlist':own+[str(O/n)for n in ('source-manifest.json','freeze.json','seal-tool-return.json')],
 'source_only':True,'canonical_record_written':False,'offline_pin_count':len(manifest['offline_audit_checked_files']),**flags}
f=write('freeze.json',freeze)
print(json.dumps({'manifest':m,'freeze':f,'own_allowlist_count':len(freeze['own_packet_allowlist']),'offline_pins':len(manifest['offline_audit_checked_files']),**flags},sort_keys=True))
