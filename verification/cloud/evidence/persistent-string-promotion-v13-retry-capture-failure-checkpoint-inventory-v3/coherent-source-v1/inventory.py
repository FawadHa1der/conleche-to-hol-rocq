#!/usr/bin/env python3
"""Finite sealed898/893 source and phase packet checkpoint inventory."""
from pathlib import Path
import hashlib,json,re,subprocess
R=Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence'
A=E/'persistent-string-promotion-v13-g7-coherent-route-source-v1'
B=E/'persistent-string-promotion-v13-g7-coherent-route-source-v2'
P=E/'persistent-string-promotion-v13-g7-coherent-route-phase-analysis-v1'
O=E/'persistent-string-promotion-v13-retry-capture-failure-checkpoint-inventory-v3/coherent-source-v1'
anchors={
 A/'source-manifest.json':'5803c15bc18526f99442b7ba54871f6a96534feb63eb7dd5f0381eb5698754ae',
 A/'freeze.json':'317d78ed04179a7741de89efe35176c666152108c94ec13b9283049fd996879a',
 A/'independent-v1/source-manifest.json':'0e9f414fb65acbf49a647d98c258ed642793ec44edd23bcbab177e41bc18082c',
 A/'independent-v1/freeze.json':'ed23dd4c72d72520e282654e3af2920a8dda7320aa4b976ca388525eddd849e1',
 B/'source-manifest.json':'7655bebbc9073f4603d78433ec0396ac27fba00578a28a1fdebedee940022edb',
 B/'freeze.json':'677d1e9c3494314207ab1099d705b48099604b92a1217e32b8101ea5836abc7e',
 B/'independent-v1/source-manifest.json':'e672b4be8ac429fb7214969dfd281211ecdb3db346ba50b3b3caa808a2352cdc',
 B/'independent-v1/freeze.json':'5e14f875fec0cfd76d65170842fde3d946ac6e9477ccf1ed76fcf2aed162da3a',
 P/'manifest.json':'c1d77b647546453b1314c15b4cb279d33537e8918697ef2f17b8a5d035acb6c3',
 P/'freeze.json':'55e217c70b59d4f65063d65d2044381e15fd13e7af97e4ffa53519b4aae5b282',
 P/'commit-allowlist.txt':'e278a04c9659fa4888331155cb79e97945bfcce13e2a311cd3f44c1a6e77c8f1',
}
def sha(raw):return hashlib.sha256(raw).hexdigest()
raws={p:p.read_bytes() for p in anchors}
for p,h in anchors.items():assert sha(raws[p])==h,str(p)
data={p:json.loads(raw) for p,raw in raws.items() if p.suffix=='.json'}
groups={}
for label,base in [('held898',A),('held893',B)]:
 groups[label+'_author']=[Path(p) for p in data[base/'freeze.json']['own_packet_allowlist']]
 peer=base/'independent-v1';m=data[peer/'source-manifest.json'];f=data[peer/'freeze.json']
 assert f['trailing_tool_return']=='seal-tool-return.json (outside self-hashing closure)'
 groups[label+'_peer']=[peer/p for p in m['own_finite_files']]+[peer/'source-manifest.json',peer/'freeze.json',peer/'seal-tool-return.json']
 assert len(groups[label+'_peer'])==f['frozen_own_file_count_including_manifest_and_freeze']+1
groups['phase_analysis']=[R/p for p in raws[P/'commit-allowlist.txt'].decode().splitlines()]
assert {k:len(v) for k,v in groups.items()}=={'held898_author':17,'held898_peer':17,'held893_author':15,'held893_peer':18,'phase_analysis':23}
selected=sorted(p for values in groups.values() for p in values)
assert len(selected)==len(set(selected))==90
assert all(p.is_relative_to(A) or p.is_relative_to(B) or p.is_relative_to(P) for p in selected)
assert all('..' not in p.parts for p in selected)
for p in selected:
 if p not in raws:raws[p]=p.read_bytes()
 if p.suffix=='.json':data[p]=json.loads(raws[p])
claims={p:[] for p in selected}
for p,h in anchors.items():claims[p].append({'authority':'explicit_sealed_anchor','sha256':h})
def descriptor(value,authority):
 if not isinstance(value,dict):return
 path,h=value.get('path'),value.get('sha256')
 if isinstance(path,str) and isinstance(h,str) and re.fullmatch('[0-9a-f]{64}',h) and Path(path) in claims:
  c={'authority':authority,'sha256':h}
  if 'bytes' in value:
   assert type(value['bytes']) is int;c['bytes']=value['bytes']
  claims[Path(path)].append(c)
for origin,j in data.items():
 for key in ['checked_files','checked_source_and_metadata','checked_source_metadata','checked_source_metadata_reconfirmed','offline_checked_files']:
  mapping=j.get(key,{})
  if not isinstance(mapping,dict):continue
  for name,value in mapping.items():
   p=Path(name)
   if p not in claims:continue
   if isinstance(value,str) and re.fullmatch('[0-9a-f]{64}',value):claims[p].append({'authority':str(origin.relative_to(R))+'#'+key,'sha256':value})
   elif isinstance(value,dict):descriptor({'path':name,**value},str(origin.relative_to(R))+'#'+key)
 for key,value in j.items():descriptor(value,str(origin.relative_to(R))+'#'+key)
 if isinstance(j.get('artifacts'),dict):
  for key,value in j['artifacts'].items():descriptor(value,str(origin.relative_to(R))+'#artifacts/'+key)
files={};count=0
for p in selected:
 raw=raws[p]
 for c in claims[p]:
  assert sha(raw)==c['sha256'],(str(p),c)
  if 'bytes' in c:assert len(raw)==c['bytes'],(str(p),c)
  count+=1
 files[str(p.relative_to(R))]={'sha256':sha(raw),'bytes':len(raw),'prior_pin_claims':claims[p],
  'pin_status':'prior_pin_confirmed' if claims[p] else 'newly_observed_trailing_control_pin'}
def git(*args):return subprocess.run(['git','-C',str(R),*args],check=True,stdout=subprocess.PIPE).stdout
scopes=[str(p.relative_to(R)) for p in [A,B,P]]
untracked=set(git('ls-files','--others','--exclude-standard','-z','--',*scopes).decode().strip('\0').split('\0'));untracked.discard('')
assert set(files)<=untracked
assert not git('ls-files','--others','--ignored','--exclude-standard','-z','--',*files)
report={
 'schema':'promotion_v13_coherent_source_checkpoint_inventory_v1',
 'scope':'Finite union of sealed898 parent/peer, sealed893 parent/peer, and phase23. Root-owned canonical targets/placement records/docs and active concrete-peer or boundary-authority work excluded.',
 'git_head_observed':git('rev-parse','HEAD').decode().strip(),'selected_count':90,
 'selected_bytes':sum(v['bytes'] for v in files.values()),
 'groups':{k:{'files':len(v),'bytes':sum(len(raws[p]) for p in v)} for k,v in groups.items()},
 'selected_files':files,'prior_pin_claims_confirmed':count,'prior_pin_confirmed_files':sum(bool(claims[p]) for p in selected),
 'newly_observed_pin_files':[str(p.relative_to(R)) for p in selected if not claims[p]],
 'all_selected_untracked_at_observation':True,'ignored_selected_files':[],
 'excluded_same_scope_untracked_paths_filename_observation_only':sorted(untracked-set(files)),
 'external_pin_targets_not_selected_or_opened':True,'failed_drafts_returns_and_superseded_reports_preserved':True,
 'sealed_source_only_flags_preserved_after_parent_canonical_placement':True,
 'selected_source_execution_or_import':False,'payload_reads_or_stats':False,'actual_jobs_run':False,'git_mutations':False,
 'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False,
}
raw=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode();allow=('\n'.join(files)+'\n').encode()
for name,body in [('inventory-v1.json',raw),('selected-source-files-allowlist-v1.txt',allow)]:
 with (O/name).open('xb') as f:f.write(body)
print(json.dumps({'inventory_sha256':sha(raw),'inventory_bytes':len(raw),'allowlist_sha256':sha(allow),'selected_count':90,'selected_bytes':report['selected_bytes'],'groups':report['groups'],'prior_pin_claims_confirmed':count,'newly_observed_pin_count':len(report['newly_observed_pin_files']),'excluded_same_scope_untracked_count':len(report['excluded_same_scope_untracked_paths_filename_observation_only']),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
