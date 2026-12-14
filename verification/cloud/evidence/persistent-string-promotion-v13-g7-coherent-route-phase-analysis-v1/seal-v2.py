#!/usr/bin/env python3
"""Seal the finite phase analysis, preserving prior unsuccessful attempts."""
from pathlib import Path
import hashlib,json
R=Path('/workspace/conleche-to-hol-rocq');O=R/'verification/cloud/evidence/persistent-string-promotion-v13-g7-coherent-route-phase-analysis-v1'
inputs=[
 'README.md','analyze.py','analyze-failed01-tool-return.json','analyze-v2.py','analysis-v1.json','analyze-tool-return-v2.json',
 'component-union.py','component-union-v1.json','component-union-tool-return-v1.json',
 'independent-v1/historical-budget-review-v1.json','independent-v1/historical-budget-review-tool-return-v1.json',
 'independent-v1/two-scenario-review-failed01-tool-return.json','independent-v1/two-scenario-review-v1.json','independent-v1/two-scenario-review-tool-return-v1.json',
 'independent-v1/component-union-review-v1.json','independent-v1/component-union-review-tool-return-v1.json','seal.py','seal-v2.py','seal-failed01-tool-return.json',
]
outputs=['manifest.json','freeze.json','commit-allowlist.txt','seal-tool-return.json']
def sha(raw):return hashlib.sha256(raw).hexdigest()
def desc(p,raw):return {'path':str(p),'sha256':sha(raw),'bytes':len(raw)}
raws={name:(O/name).read_bytes() for name in inputs}
def exit_code(name):
 value=json.loads(raws[name])
 return value['exit_code'] if name.startswith('independent-v1/') else value['result']['exit_code']
for name,h in {
 'analysis-v1.json':'cff626771a791b5e9c63ac57e503f776b504d3c1943dcb9698c3a546ffd1d20f',
 'component-union-v1.json':'b33c75e21e6c159ce75bb99984ea0cb4d7ec74e02e308a7c795646879d20d058',
 'independent-v1/historical-budget-review-v1.json':'79350994e527ca1439af29cce00083ec75396f68ba347a5751c9795befa4c780',
 'independent-v1/two-scenario-review-v1.json':'38f7e6b699db758663cbe949c5a686f9d589b01b883c12e4f76e945e9e63fd7b',
 'independent-v1/component-union-review-v1.json':'e4b1f308af5826d15ec66efb8f4313aeec164cd9aafed206ce9d0ecfe93aec7a',
}.items():assert sha(raws[name])==h,name
for name in ['independent-v1/historical-budget-review-v1.json','independent-v1/two-scenario-review-v1.json','independent-v1/component-union-review-v1.json']:
 assert json.loads(raws[name])['source_review_passed'] is True,name
for name in ['analyze-tool-return-v2.json','component-union-tool-return-v1.json','independent-v1/historical-budget-review-tool-return-v1.json','independent-v1/two-scenario-review-tool-return-v1.json','independent-v1/component-union-review-tool-return-v1.json']:
 assert exit_code(name)==0,name
for name in ['analyze-failed01-tool-return.json','independent-v1/two-scenario-review-failed01-tool-return.json','seal-failed01-tool-return.json']:
 assert exit_code(name)==1,name
checked={}
for name in ['analysis-v1.json','component-union-v1.json']:
 j=json.loads(raws[name]);assert j['full_port_complete'] is False and j['proof_acceptance'] is False
 for path,pin in j['checked_source_metadata'].items():
  raw=Path(path).read_bytes();assert sha(raw)==pin['sha256'] and len(raw)==pin['bytes'],path
  assert path not in checked or checked[path]==pin,path
  checked[path]=pin
own=sorted(inputs+outputs);assert len(own)==len(set(own))==23
allow=('\n'.join(str((O/name).relative_to(R)) for name in own)+'\n').encode()
with (O/'commit-allowlist.txt').open('xb') as f:f.write(allow)
def save(name,j):
 raw=(json.dumps(j,indent=2,sort_keys=True)+'\n').encode()
 with (O/name).open('xb') as f:f.write(raw)
 return desc(O/name,raw)
manifest=save('manifest.json',{
 'schema':'promotion_v13_g7_coherent_route_phase_analysis_manifest_v1',
 'artifacts':{name:desc(O/name,raw) for name,raw in sorted(raws.items())},
 'own_packet_allowlist':own,'commit_allowlist':desc(O/'commit-allowlist.txt',allow),
 'checked_source_metadata_reconfirmed':checked,
 'phase_scope':'Two conditional source-component scenarios and a direct901 component minimum; no complete operational authority audit or full U/K/R fit claim.',
 'prior_failed_attempts_preserved':True,'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False,
})
freeze=save('freeze.json',{
 'schema':'promotion_v13_g7_coherent_route_phase_analysis_freeze_v1','manifest':manifest,
 'selected_analysis':desc(O/'analysis-v1.json',raws['analysis-v1.json']),
 'component_addendum':desc(O/'component-union-v1.json',raws['component-union-v1.json']),
 'independent_analysis_review':desc(O/'independent-v1/two-scenario-review-v1.json',raws['independent-v1/two-scenario-review-v1.json']),
 'independent_component_review':desc(O/'independent-v1/component-union-review-v1.json',raws['independent-v1/component-union-review-v1.json']),
 'commit_allowlist':desc(O/'commit-allowlist.txt',allow),'finite_source_analysis_frozen':True,
 'complete_runtime_authority_audit_passed':False,'initial_stage_admitted':False,'final_phase_admitted':False,
 'feasibility_or_impossibility_proved':False,'proof_acceptance':False,'full_port_complete':False,
})
print(json.dumps({'manifest':manifest,'freeze':freeze,'commit_allowlist':desc(O/'commit-allowlist.txt',allow),'own_packet_files':23,'source_metadata_pins_rechecked':len(checked),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
