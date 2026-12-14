#!/usr/bin/env python3
"""Seal finite forecasts and held-byte accounting, without runtime admission."""
from pathlib import Path
import hashlib,json
R=Path('/workspace/conleche-to-hol-rocq');O=R/'verification/cloud/evidence/persistent-string-promotion-v13-g7-coherent-route-phase-analysis-v2/compact-root-addendum-v1'
inputs=['README.md','derive.py','forecast-v1.json','forecast-tool-return-v1.json','account-peer.py','held-peer-accounting-v1.json','held-peer-accounting-tool-return-v1.json',
 'independent-v1/compact-root-forecast-v1.json','independent-v1/compact-root-forecast-tool-return-v1.json',
 'independent-v1/held-peer-accounting-review-v1.json','independent-v1/held-peer-accounting-review-tool-return-v1.json',
 'independent-v1/author-accounting-crosscheck-tool-return.json','seal.py']
outputs=['manifest.json','freeze.json','commit-allowlist.txt','seal-tool-return.json']
def sha(raw):return hashlib.sha256(raw).hexdigest()
def desc(path,raw):return {'path':str(path),'sha256':sha(raw),'bytes':len(raw)}
raws={name:(O/name).read_bytes() for name in inputs}
for name,h in {
 'forecast-v1.json':'0556ca9a4be2dc8bd5389a5c4f4923061dc133682f815ab735f014ddc3e0b30d',
 'held-peer-accounting-v1.json':'b37941f0efe8a829e61c87f5f943aa83a273fc37cc50b2caf3f0aabb54621069',
 'independent-v1/compact-root-forecast-v1.json':'3db6ae15226db727098473ebb487e6af1fa950efcd05cc42ce5e0d09d264330d',
 'independent-v1/held-peer-accounting-review-v1.json':'d92cc0f95fe02e839b906dd1e4f495fd64c3f05d16c57bc4c24b6a210ccaeeb8',
}.items():assert sha(raws[name])==h,name
for name in ['independent-v1/compact-root-forecast-v1.json','independent-v1/held-peer-accounting-review-v1.json']:
 assert json.loads(raws[name])['source_review_passed'] is True,name
for name in ['forecast-tool-return-v1.json','held-peer-accounting-tool-return-v1.json']:
 assert json.loads(raws[name])['result']['exit_code']==0,name
for name in ['independent-v1/compact-root-forecast-tool-return-v1.json','independent-v1/held-peer-accounting-review-tool-return-v1.json','independent-v1/author-accounting-crosscheck-tool-return.json']:
 assert json.loads(raws[name])['exit_code']==0,name
pins={}
for name in ['forecast-v1.json','held-peer-accounting-v1.json']:
 j=json.loads(raws[name]);assert j['proof_acceptance'] is False and j['full_port_complete'] is False
 for path,pin in j['checked_source_metadata'].items():
  raw=Path(path).read_bytes();assert len(raw)==pin['bytes'] and sha(raw)==pin['sha256'],path
  assert path not in pins or pins[path]==pin; pins[path]=pin
own=sorted(inputs+outputs);assert len(own)==len(set(own))==17
allow=('\n'.join(str((O/name).relative_to(R)) for name in own)+'\n').encode()
with (O/'commit-allowlist.txt').open('xb') as f:f.write(allow)
def save(name,j):
 raw=(json.dumps(j,indent=2,sort_keys=True)+'\n').encode()
 with (O/name).open('xb') as f:f.write(raw)
 return desc(O/name,raw)
manifest=save('manifest.json',{
 'schema':'promotion_v13_compact_root_peer_budget_addendum_manifest_v1',
 'artifacts':{name:desc(O/name,raw) for name,raw in sorted(raws.items())},'checked_source_metadata_reconfirmed':pins,
 'own_packet_allowlist':own,'commit_allowlist':desc(O/'commit-allowlist.txt',allow),
 'prior_phase23_packet_unchanged':True,'canonical_peer_placement_or_root_issuance_accepted':False,
 'full_U_K_R_bound_complete':False,'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False,
})
freeze=save('freeze.json',{
 'schema':'promotion_v13_compact_root_peer_budget_addendum_freeze_v1','manifest':manifest,
 'root_forecast':desc(O/'forecast-v1.json',raws['forecast-v1.json']),
 'held_peer_accounting':desc(O/'held-peer-accounting-v1.json',raws['held-peer-accounting-v1.json']),
 'independent_root_forecast':desc(O/'independent-v1/compact-root-forecast-v1.json',raws['independent-v1/compact-root-forecast-v1.json']),
 'independent_held_peer_accounting':desc(O/'independent-v1/held-peer-accounting-review-v1.json',raws['independent-v1/held-peer-accounting-review-v1.json']),
 'commit_allowlist':desc(O/'commit-allowlist.txt',allow),'finite_source_metadata_addendum_frozen':True,
 'actual_root_record_generated':False,'initial_stage_admitted':False,'final_phase_admitted':False,
 'feasibility_or_impossibility_proved':False,'proof_acceptance':False,'full_port_complete':False,
})
print(json.dumps({'manifest':manifest,'freeze':freeze,'commit_allowlist':desc(O/'commit-allowlist.txt',allow),'own_packet_files':17,'source_metadata_pins_rechecked':len(pins),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
