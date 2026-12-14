import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');O=Path(__file__).parent;pins={}
F={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,'filesystem_reader_implemented':False,'verifier_executed':False}
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(x):return (json.dumps(x,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def read(p,h=None):
 p=str(p);b=Path(p).read_bytes();d=sha(b);assert h is None or d==h,(p,h,d);assert p not in pins or pins[p]==d;pins[p]=d;return b
def write(p,b):
 with p.open('xb')as f:f.write(b)
plan=json.loads(read(O/'plan.json','03bda158576fb026dfb1d090d0ebabc2778135c42cc5d4c87739dca7765d4fd4'))
assert plan['check_count']==94 and plan['verifier_source_created']is False and plan['source_finalization_pending_actual_issuer_root']is True
for p,h in plan['checked_source_metadata'].items():read(p,h)
I=O/'independent-inventory-v1';inventory=json.loads(read(I/'inventory.json','89b136d7acde127118833bc524d579306ad16d10b02ec43e5e57f268b4c20448'))
assert inventory['AST_conservation_plan']['expected_total_literal_value_changes_when_complete']==54
for p,v in inventory['observed_offline_analysis_inputs'].items():read(p,v['sha256']if isinstance(v,dict)else v)
manifest=json.loads(read(I/'manifest.json','8818745208e63569ef392ceaf2ead8bd8bbf2327ff1ed30a64c7a19c13723140'))
read(I/'freeze.json','c068293e5ab9df8b1c9377b38f586914743afa9392741c56a600e2b0350d333e')
for p,v in manifest['analysis_files'].items():assert len(read(p,v['sha256']))==v['bytes']
own=['plan.py','plan.json','plan-tool-return.json','README.md','seal.py']
child=['independent-inventory-v1/'+n for n in ['analyze.py','analyze-v2.py','inventory.json','failed-attempt-tool-return.json','tool-return.json','README.md','manifest.json','freeze.json','seal-tool-return.json']]
allow=sorted(own+child+['manifest.json','freeze.json','commit-allowlist.txt','seal-tool-return.json'])
write(O/'commit-allowlist.txt',('\n'.join(str((O/p).relative_to(R))for p in allow)+'\n').encode())
for p in own+child+['commit-allowlist.txt']:read(O/p)
m={'schema':'promotion_v13_retry_verifier_historical_plan_manifest_v1','plan':{'path':str(O/'plan.json'),'sha256':pins[str(O/'plan.json')]},'historical_pending_observations_preserved':True,'independent_inventory_bound':True,'offline_checked_files':dict(sorted(pins.items())),'offline_pin_count':len(pins),'own_packet_allowlist':[str((O/p).relative_to(R))for p in allow],'offline_audit_only':True,**F}
b=enc(m);write(O/'manifest.json',b);f={'schema':'promotion_v13_retry_verifier_historical_plan_freeze_v1','manifest':{'path':str(O/'manifest.json'),'sha256':sha(b)},'historical_plan_only':True,**F};z=enc(f);write(O/'freeze.json',z)
print(json.dumps({'manifest_sha256':sha(b),'freeze_sha256':sha(z),'offline_pins':len(pins),'allowlist_paths':len(allow),**F},sort_keys=True))
