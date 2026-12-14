#!/usr/bin/env python3
"""Seal this finite inventory only; selected sources remain untouched."""
from pathlib import Path
import hashlib,json
R=Path('/workspace/conleche-to-hol-rocq');O=R/'verification/cloud/evidence/persistent-string-promotion-v13-retry-capture-failure-checkpoint-inventory-v3/coherent-source-v1'
inputs=['README.md','inventory.py','inventory-v1.json','inventory-tool-return-v1.json','selected-source-files-allowlist-v1.txt','independent-v1/independent-review-v1.json','independent-v1/independent-review-tool-return-v1.json','seal.py']
outputs=['manifest.json','freeze.json','own-packet-allowlist-v1.txt','seal-tool-return-v1.json']
def sha(raw):return hashlib.sha256(raw).hexdigest()
def desc(path,raw):return {'path':str(path),'sha256':sha(raw),'bytes':len(raw)}
raws={name:(O/name).read_bytes() for name in inputs}
for name,h in {
 'inventory-v1.json':'fd4d8a2c46f3d4aa727dfd739a9f79d7a2268813260a4fcf19b40eedd60fd57e',
 'selected-source-files-allowlist-v1.txt':'1c22c1622518655c013ef5ab6d69e382e55c6f57bfbae08205ab09e0c148ac18',
 'independent-v1/independent-review-v1.json':'2e0f9ae817db339af0f7092f4b15846d00492c4af3a83a126d81a25e75d46b30',
}.items():assert sha(raws[name])==h,name
review=json.loads(raws['independent-v1/independent-review-v1.json'])
assert review['inventory_review_passed'] is True
assert json.loads(raws['inventory-tool-return-v1.json'])['result']['exit_code']==0
returns=json.loads(raws['independent-v1/independent-review-tool-return-v1.json'])
assert returns['schema']=='promotion_v13_coherent_source_inventory_peer_actual_returns_v1'
assert returns['independent_review_result']['exit_code']==returns['author_crosscheck_result']['exit_code']==0
j=json.loads(raws['inventory-v1.json'])
assert j['selected_count']==90 and j['selected_bytes']==2760288
assert j['proof_acceptance'] is False and j['full_port_complete'] is False
assert raws['selected-source-files-allowlist-v1.txt'].decode().splitlines()==sorted(j['selected_files'])
for rel,pin in j['selected_files'].items():
 p=R/rel
 assert p.is_relative_to(R/'verification/cloud/evidence') and '..' not in p.parts
 raw=p.read_bytes();assert len(raw)==pin['bytes'] and sha(raw)==pin['sha256'],rel
own=sorted(inputs+outputs);assert len(own)==len(set(own))==12
allow=('\n'.join(str((O/name).relative_to(R)) for name in own)+'\n').encode()
with (O/'own-packet-allowlist-v1.txt').open('xb') as f:f.write(allow)
def save(name,value):
 raw=(json.dumps(value,indent=2,sort_keys=True)+'\n').encode()
 with (O/name).open('xb') as f:f.write(raw)
 return desc(O/name,raw)
manifest=save('manifest.json',{
 'schema':'promotion_v13_coherent_source_checkpoint_inventory_manifest_v1',
 'artifacts':{name:desc(O/name,raw) for name,raw in sorted(raws.items())},
 'own_packet_allowlist':own,'own_packet_allowlist_descriptor':desc(O/'own-packet-allowlist-v1.txt',allow),
 'selected_source_count':90,'selected_source_bytes':2760288,'all_selected_source_pins_rechecked':True,
 'git_mutations':False,'actual_jobs_run':False,'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False,
})
freeze=save('freeze.json',{
 'schema':'promotion_v13_coherent_source_checkpoint_inventory_freeze_v1','manifest':manifest,
 'inventory':desc(O/'inventory-v1.json',raws['inventory-v1.json']),
 'independent_inventory_review':desc(O/'independent-v1/independent-review-v1.json',raws['independent-v1/independent-review-v1.json']),
 'own_packet_allowlist':desc(O/'own-packet-allowlist-v1.txt',allow),
 'finite_source_metadata_inventory_frozen':True,'trailing_seal_tool_return_separately_preserved':True,
 'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False,
})
print(json.dumps({'manifest':manifest,'freeze':freeze,'own_packet_files':12,'selected_source_count':90,'selected_source_bytes':2760288,'own_packet_allowlist':desc(O/'own-packet-allowlist-v1.txt',allow),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
