#!/usr/bin/env python3
"""Seal only the finite source checkpoint inventory and its two review stages."""
from pathlib import Path
import hashlib
import json
R=Path('/workspace/conleche-to-hol-rocq')
O=R/'verification/cloud/evidence/persistent-string-promotion-v13-retry-capture-failure-checkpoint-inventory-v2/repair-source-v1'
inputs=[
 'README.md','inventory.py','inventory-v1.json','inventory-tool-return-v1.json','selected-source-files-allowlist-v1.txt',
 'inventory-v2.py','inventory-v2.json','inventory-tool-return-v2.json','selected-source-files-allowlist-v2.txt',
 'independent-v1/repair-inventory-review-v1.json','independent-v1/repair-inventory-tool-return-v1.json',
 'independent-v1/repair-inventory-review-v2.json','independent-v1/repair-inventory-tool-return-v2.json',
 'independent-v1/selected-repair-files-v1.txt','independent-v1/selected-repair-files-v2.txt',
 'independent-v1/author-inventory-v2-crosscheck.json','independent-v1/author-inventory-v2-crosscheck-tool-return.json',
 'seal.py',
]
outputs=['manifest.json','freeze.json','own-packet-allowlist-v1.txt','seal-tool-return-v1.json']
def sha(raw):return hashlib.sha256(raw).hexdigest()
def desc(p,raw):return {'path':str(p),'sha256':sha(raw),'bytes':len(raw)}
def save(name,obj):
 raw=(json.dumps(obj,indent=2,sort_keys=True)+'\n').encode()
 with (O/name).open('xb') as f:f.write(raw)
 return desc(O/name,raw)
raws={p:(O/p).read_bytes() for p in inputs}
assert sha(raws['inventory-v1.json'])=='f1fe90a2d9e2a487e7113a5f029321997b78ba51f78455449806d2c550c80a2a'
assert sha(raws['inventory-v2.json'])=='3273edf3eb141a827c85ff235a27fe45ccbb0be59ea35bcc069348bf8f3ac05a'
assert sha(raws['selected-source-files-allowlist-v2.txt'])=='dbeeacfc24ee074792d5055d6b49cbbd0787680e4e983488db31e529060d9ac4'
assert sha(raws['independent-v1/repair-inventory-review-v1.json'])=='ea4e30d9652321f12c2947e8d6381aee1a9d7f1dd136ee030e77366811792966'
assert sha(raws['independent-v1/repair-inventory-review-v2.json'])=='b31cb4aa6ec957d65fd9ad5f13fcc7fdf3a13e98097e27f82de8c5003b984158'
assert sha(raws['independent-v1/author-inventory-v2-crosscheck.json'])=='88bfa5ab896143312bfa728101397e16bf60d76144b7d25183a6ec53d0a538e7'
peer=json.loads(raws['independent-v1/repair-inventory-review-v2.json'])
assert peer['inventory_review_passed'] is True and peer['blocking_findings']==[]
assert peer['selected_count']==40 and peer['selected_bytes']==466763
assert raws['independent-v1/selected-repair-files-v2.txt']==raws['selected-source-files-allowlist-v2.txt']
inventory=json.loads(raws['inventory-v2.json'])
assert inventory['selected_count']==40 and inventory['selected_bytes']==466763
assert inventory['proof_acceptance'] is False and inventory['full_port_complete'] is False
for name in ['inventory-tool-return-v1.json','inventory-tool-return-v2.json','independent-v1/repair-inventory-tool-return-v1.json','independent-v1/repair-inventory-tool-return-v2.json','independent-v1/author-inventory-v2-crosscheck-tool-return.json']:
 assert json.loads(raws[name])['result']['exit_code']==0,name
selected=inventory['selected_files']
assert raws['selected-source-files-allowlist-v2.txt'].decode().splitlines()==sorted(selected)
for rel,pin in selected.items():
 p=R/rel
 assert p.is_relative_to(R/'verification/cloud/evidence/persistent-string-promotion-v13-g7-anchor-key-repair-source-v1') and '..' not in p.parts
 raw=p.read_bytes()
 assert len(raw)==pin['bytes'] and sha(raw)==pin['sha256'],rel
own=sorted(inputs+outputs)
assert len(own)==len(set(own))==22
allow=('\n'.join(str((O/name).relative_to(R)) for name in own)+'\n').encode()
with (O/'own-packet-allowlist-v1.txt').open('xb') as f:f.write(allow)
manifest=save('manifest.json',{
 'schema':'promotion_v13_g7_repair_checkpoint_inventory_manifest_v1',
 'artifacts':{name:desc(O/name,raw) for name,raw in sorted(raws.items())},
 'own_packet_allowlist':own,'own_packet_allowlist_descriptor':desc(O/'own-packet-allowlist-v1.txt',allow),
 'selected_source_count':40,'selected_source_bytes':466763,'selected_sources_rechecked_unchanged':True,
 'proof_acceptance':False,'full_port_complete':False,'runtime_admission':False,'actual_jobs_run':False,'git_mutations':False,
})
freeze=save('freeze.json',{
 'schema':'promotion_v13_g7_repair_checkpoint_inventory_freeze_v1','manifest':manifest,
 'selected_inventory':desc(O/'inventory-v2.json',raws['inventory-v2.json']),
 'independent_final_review':desc(O/'independent-v1/repair-inventory-review-v2.json',raws['independent-v1/repair-inventory-review-v2.json']),
 'own_packet_allowlist':desc(O/'own-packet-allowlist-v1.txt',allow),
 'finite_source_metadata_inventory_frozen':True,'prior_inventory_and_review_preserved':True,
 'trailing_seal_tool_return_separately_preserved':True,'proof_acceptance':False,'full_port_complete':False,'runtime_admission':False,
})
print(json.dumps({'manifest':manifest,'freeze':freeze,'own_packet_files':22,'selected_source_count':40,'selected_source_bytes':466763,'own_packet_allowlist':desc(O/'own-packet-allowlist-v1.txt',allow),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
