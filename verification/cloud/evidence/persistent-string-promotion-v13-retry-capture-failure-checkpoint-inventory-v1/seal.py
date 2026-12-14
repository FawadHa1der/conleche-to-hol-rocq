#!/usr/bin/env python3
"""Seal this finite metadata inventory only; selected source files stay untouched."""
from pathlib import Path
import hashlib
import json

R = Path('/workspace/conleche-to-hol-rocq')
O = R/'verification/cloud/evidence/persistent-string-promotion-v13-retry-capture-failure-checkpoint-inventory-v1'
inputs = [
    'README.md','inventory.py','inventory-v1.json','inventory-tool-return-v1.json',
    'selected-source-files-allowlist-v1.txt',
    'independent-v1/phase-new-files-allowlist-v1.txt',
    'independent-v1/phase-inventory-tool-return-v1.json',
    'independent-v1/phase-inventory-v1.json',
    'independent-v1/combined-inventory-review-v1.json',
    'independent-v1/combined-inventory-review-tool-return-v1.json',
    'seal.py',
]
outputs = ['manifest.json','freeze.json','own-packet-allowlist-v1.txt','seal-tool-return-v1.json']
def sha(raw):
    return hashlib.sha256(raw).hexdigest()
def desc(path,raw):
    return {'path':str(path),'bytes':len(raw),'sha256':sha(raw)}
def save(name,obj):
    raw = (json.dumps(obj,indent=2,sort_keys=True)+'\n').encode()
    with (O/name).open('xb') as f:
        f.write(raw)
    return desc(O/name,raw)
raws = {name:(O/name).read_bytes() for name in inputs}
assert sha(raws['inventory-v1.json']) == '79bfcc4bb8661fa12a9026f7e0b3122d5ec64cb0e518efe5b6004beb8638491d'
assert sha(raws['selected-source-files-allowlist-v1.txt']) == '479647e368c752cc73cc4aa337b404f605faa2f011139105f005532d5f58b988'
assert sha(raws['independent-v1/phase-inventory-v1.json']) == 'd7d2466b217c80b2fa4bc09112a79d416c72fac6a017f5ac81cbc2bb048d479c'
assert sha(raws['independent-v1/combined-inventory-review-v1.json']) == '15448a8fd293bc20f1598e46e8a154a5ad021c4b706e3a25ad1f0a8933e235ec'
peer = json.loads(raws['independent-v1/combined-inventory-review-v1.json'])
assert peer['inventory_review_passed'] is True and peer['blocking_findings'] == []
assert peer['independent_selected_count'] == 133 and peer['independent_selected_bytes'] == 918231
assert peer['reviewed_inventory_source']['sha256'] == sha(raws['inventory.py'])
inventory = json.loads(raws['inventory-v1.json'])
assert inventory['selected_count'] == 133 and inventory['selected_bytes'] == 918231
assert inventory['proof_acceptance'] is False and inventory['full_port_complete'] is False
for name in ['inventory-tool-return-v1.json','independent-v1/phase-inventory-tool-return-v1.json','independent-v1/combined-inventory-review-tool-return-v1.json']:
    assert json.loads(raws[name])['result']['exit_code'] == 0, name
selected = inventory['selected_files']
assert raws['selected-source-files-allowlist-v1.txt'].decode().splitlines() == sorted(selected)
for rel,pin in selected.items():
    p = R/rel
    assert p.is_relative_to(R/'verification/cloud') and '..' not in p.parts
    raw = p.read_bytes()
    assert len(raw) == pin['bytes'] and sha(raw) == pin['sha256'], rel
own = sorted(inputs+outputs)
assert len(own) == len(set(own)) == 15
allow = ('\n'.join(str((O/name).relative_to(R)) for name in own)+'\n').encode()
with (O/'own-packet-allowlist-v1.txt').open('xb') as f:
    f.write(allow)
manifest = save('manifest.json', {
    'schema':'promotion_v13_retry_capture_failure_checkpoint_inventory_manifest_v1',
    'artifacts':{name:desc(O/name,raw) for name,raw in sorted(raws.items())},
    'own_packet_allowlist':own,
    'own_packet_allowlist_descriptor':desc(O/'own-packet-allowlist-v1.txt',allow),
    'selected_source_count':133,'selected_source_bytes':918231,
    'selected_source_files_rechecked_unchanged':True,
    'selected_source_files_allowlist':desc(O/'selected-source-files-allowlist-v1.txt',raws['selected-source-files-allowlist-v1.txt']),
    'proof_acceptance':False,'full_port_complete':False,'runtime_admission':False,
    'git_mutations':False,'actual_jobs_run':False,
})
freeze = save('freeze.json', {
    'schema':'promotion_v13_retry_capture_failure_checkpoint_inventory_freeze_v1',
    'manifest':manifest,'inventory':desc(O/'inventory-v1.json',raws['inventory-v1.json']),
    'independent_combined_review':desc(O/'independent-v1/combined-inventory-review-v1.json',raws['independent-v1/combined-inventory-review-v1.json']),
    'own_packet_allowlist':desc(O/'own-packet-allowlist-v1.txt',allow),
    'source_metadata_inventory_frozen':True,'trailing_seal_tool_return_separately_preserved':True,
    'proof_acceptance':False,'full_port_complete':False,'runtime_admission':False,
})
print(json.dumps({'manifest':manifest,'freeze':freeze,'own_packet_files':15,'selected_source_count':133,'selected_source_bytes':918231,'own_packet_allowlist':desc(O/'own-packet-allowlist-v1.txt',allow),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
