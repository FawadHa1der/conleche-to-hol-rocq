#!/usr/bin/env python3
"""Add the now-frozen follow-on plan to the preserved finite source inventory."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
R=Path('/workspace/conleche-to-hol-rocq')
E=R/'verification/cloud/evidence'
P=E/'persistent-string-promotion-v13-g7-anchor-key-repair-source-v1'
Q=P/'independent-v1'
O=E/'persistent-string-promotion-v13-retry-capture-failure-checkpoint-inventory-v2/repair-source-v1'
def sha(raw): return hashlib.sha256(raw).hexdigest()
oldraw=(O/'inventory-v1.json').read_bytes()
assert sha(oldraw)=='f1fe90a2d9e2a487e7113a5f029321997b78ba51f78455449806d2c550c80a2a'
old=json.loads(oldraw)
assert old['selected_count']==28 and old['selected_bytes']==412544
assert old['prior_pin_claims_confirmed']==68
anchors={
 P/'follow-on-plan.json':'dcc5262aeb80d46cee4e1cf81cf5d948516aec27dbfec4643b022d8f55d88b26',
 P/'follow-on-plan-freeze.json':'0335a162f6d6b5f0ce95a36863f561b0dc4bcb9e0a45c63c237b43bc3f38fe45',
 Q/'dependency-manifest.json':'3f65ea3c9a58b8ac06e15db8762baa311f46803ec219bea218619b3ed666ad9d',
 Q/'dependency-freeze.json':'328b003688abb6623888997dec7323ed47110051ee274cb1b22f65fec35a23ab',
 Q/'dependency-note.json':'d6efe1479bb5fb8809ff75aab6f762eeeffc06646ac3062f756e445cc1180276',
}
raws={p:p.read_bytes() for p in anchors}
for p,h in anchors.items(): assert sha(raws[p])==h,str(p)
data={p:json.loads(raw) for p,raw in raws.items()}
parent=[Path(x) for x in data[P/'follow-on-plan-freeze.json']['own_packet_allowlist']]
peer=[Q/x for x in data[Q/'dependency-manifest.json']['additive_note_file_allowlist']]
assert len(parent)==len(set(parent))==5 and len(peer)==len(set(peer))==7
assert set(parent).isdisjoint(peer)
addition=sorted(parent+peer)
assert all(p.is_relative_to(P) and '..' not in p.parts for p in addition)
oldpaths={R/p for p in old['selected_files']}
assert oldpaths.isdisjoint(addition)
selected=sorted(oldpaths|set(addition))
assert len(selected)==40
for p in selected:
 if p not in raws: raws[p]=p.read_bytes()
 if p.suffix=='.json': data[p]=json.loads(raws[p])
for rel,pin in old['selected_files'].items():
 raw=raws[R/rel]
 assert len(raw)==pin['bytes'] and sha(raw)==pin['sha256'],rel
claims={p:list(old['selected_files'][str(p.relative_to(R))]['prior_pin_claims']) if p in oldpaths else [] for p in selected}
for p,h in anchors.items(): claims[p].append({'authority':'explicit_new_plan_anchor','sha256':h})
def descriptor(obj,authority):
 if not isinstance(obj,dict): return
 path,h=obj.get('path'),obj.get('sha256')
 if isinstance(path,str) and isinstance(h,str) and re.fullmatch('[0-9a-f]{64}',h) and Path(path) in claims:
  c={'authority':authority,'sha256':h}
  if 'bytes' in obj:
   assert type(obj['bytes']) is int
   c['bytes']=obj['bytes']
  claims[Path(path)].append(c)
# Add authorities from the twelve newly selected files only; the old inventory
# already records the complete finite authority set used for its old28.
for origin in addition:
 if origin.suffix!='.json': continue
 obj=data[origin]
 mapping=obj.get('checked_files',{})
 assert isinstance(mapping,dict)
 for name,value in mapping.items():
  p=Path(name)
  if p in claims and isinstance(value,str) and re.fullmatch('[0-9a-f]{64}',value):
   claims[p].append({'authority':str(origin.relative_to(R))+'#checked_files','sha256':value})
  elif p in claims and isinstance(value,dict): descriptor({'path':name,**value},str(origin.relative_to(R))+'#checked_files')
 for key,value in obj.items(): descriptor(value,str(origin.relative_to(R))+'#'+key)
files={}; checks=0
for p in selected:
 raw=raws[p]
 for c in claims[p]:
  assert sha(raw)==c['sha256'],(str(p),c)
  if 'bytes' in c: assert len(raw)==c['bytes'],(str(p),c)
  checks+=1
 files[str(p.relative_to(R))]={'bytes':len(raw),'sha256':sha(raw),'prior_pin_claims':claims[p],'pin_status':'prior_pin_confirmed' if claims[p] else 'newly_observed_trailing_control_pin'}
def git(*args): return subprocess.run(['git','-C',str(R),*args],check=True,stdout=subprocess.PIPE).stdout
untracked=set(git('ls-files','--others','--exclude-standard','-z','--',str(P.relative_to(R))).decode().strip('\0').split('\0'));untracked.discard('')
assert untracked==set(files),(sorted(untracked-set(files)),sorted(set(files)-untracked))
assert not git('ls-files','--others','--ignored','--exclude-standard','-z','--',str(P.relative_to(R)))
result={
 'schema':'promotion_v13_g7_repair_checkpoint_inventory_v2',
 'scope':'Finite frozen source28 plus newly frozen parent-plan5 and independent dependency-note7; no recursive dependency expansion or semantic revalidation.',
 'prior_inventory':{'path':str(O/'inventory-v1.json'),'sha256':sha(oldraw),'bytes':len(oldraw)},
 'prior_source_inventory_retained_unchanged':True,'selected_count':40,'selected_bytes':sum(v['bytes'] for v in files.values()),
 'groups':{'source_parent':{'files':12,'bytes':326500},'source_peer':{'files':16,'bytes':86044},'plan_parent':{'files':5,'bytes':sum(len(raws[p]) for p in parent)},'dependency_peer':{'files':7,'bytes':sum(len(raws[p]) for p in peer)}},
 'selected_files':files,'prior_pin_claims_confirmed':checks,'old_inventory_claims_retained':68,
 'prior_pin_confirmed_files':sum(bool(claims[p]) for p in selected),
 'newly_observed_pin_files':[str(p.relative_to(R)) for p in selected if not claims[p]],
 'git_head_observed':git('rev-parse','HEAD').decode().strip(),'all_selected_untracked_at_observation':True,
 'selected_set_equals_all_untracked_in_repair_source_scope':True,'missing_extra_or_ignored_scoped_files':[],
 'failed01_and_first_failure_return_preserved':True,'old_independent_allowlist_preserved':True,
 'external_payload_reads':False,'selected_sources_imported_or_executed':False,'git_mutations':False,'actual_jobs_run':False,
 'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False,
}
raw=(json.dumps(result,indent=2,sort_keys=True)+'\n').encode();allow=('\n'.join(files)+'\n').encode()
for name,content in [('inventory-v2.json',raw),('selected-source-files-allowlist-v2.txt',allow)]:
 with (O/name).open('xb') as f:f.write(content)
print(json.dumps({'selected_count':40,'selected_bytes':result['selected_bytes'],'groups':result['groups'],'prior_pin_claims_confirmed':checks,'newly_observed_pin_count':len(result['newly_observed_pin_files']),'inventory_sha256':sha(raw),'allowlist_sha256':sha(allow),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
