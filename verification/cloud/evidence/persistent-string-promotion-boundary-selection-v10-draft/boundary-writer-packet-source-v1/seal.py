"""Freeze held source and finite exact source metadata; no generated targets."""
import hashlib,json
from pathlib import Path
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v10-draft/boundary-writer-packet-source-v1');files={}
def add(path,expected=None):
 p=Path(path);raw=p.read_bytes();assert len(raw)<=32*2**20
 sha=hashlib.sha256(raw).hexdigest();assert expected is None or expected==sha
 assert str(p)not in files or files[str(p)]==sha;files[str(p)]=sha;return raw
source=add(H/'build.draft02.py','94992ab45e7ee89abb1a6e048ae742625edb9df2ae19f8971a85a1e97e8a44da')
scope={'__name__':'_held_staged_source_seal','__file__':str(H/'build.draft02.py')};exec(compile(source,scope['__file__'],'exec'),scope)
parent=H.parent/'capture-packet-source-v1/manifest.json'
manifest=json.loads(add(parent,'701d36488964606b03cfc53d2364c567b168690a56ca03f8f4825b3990d84fa5'))
# Exactly one previously reviewed finite source manifest; never ancestry closure.
assert manifest['file_count']==48 and len(manifest['files'])==48
for path,sha in manifest['files'].items():add(path,sha)
for value in [*scope['FIXED'].values(),*scope['BASELINES'].values()]:add(value['path'],value['sha256'])
old_sources,_=scope['source_tables'](add(scope['BASELINES']['boundary']['path'],scope['BASELINES']['boundary']['sha256']))
for value in old_sources.values():add(value['path'],value['sha256'])
implementation=json.loads(add(scope['FIXED']['old_implementation']['path'],scope['FIXED']['old_implementation']['sha256']))
for path,sha in implementation['bootstrap_sources'].items():add(path,sha)
guard=json.loads(add(scope['FIXED']['guard_template']['path'],scope['FIXED']['guard_template']['sha256']))
for key in ('guard','outer'):add(guard[key]['path'],guard[key]['sha256'])
own=['build.py','test_build.py','test_build.draft02.py','test_build.draft03.py','source-checks.json','source-checks-v2.json','test-build-first-actual-return.json','test-build-selected-actual-return.json','test-build-draft03-actual-return.json','CONTRACT.md','CONTRACT-v2.md','PARAMETERS.writer.pending.json','PARAMETERS.boundary.pending.json','seal.py']
for name in own:add(H/name)
report=json.loads((H/'source-checks-v2.json').read_bytes())
assert report['check_count']==339 and report['fictional_selected_count']==263
assert report['held_buffers_written']is report['actual_root_observation_used']is report['actual_selected_leaf_stats_or_hashes_observed']is False
selected={'path':str(H/'build.draft02.py'),'sha256':files[str(H/'build.draft02.py')]}
def write(path,value):
 with path.open('x')as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')
 return {'path':str(path),'sha256':hashlib.sha256(path.read_bytes()).hexdigest()}
result={'schema':'promotion_v13_held_boundary_writer_packet_source_manifest_v1','source':selected,'file_count':len(files),'files':dict(sorted(files.items())),'author_check_count':339,'held_outputs_written':False,'context_authority_issued':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
m=write(H/'manifest.json',result)
f=write(H/'freeze.json',{'schema':'promotion_v13_held_boundary_writer_packet_source_freeze_v1','manifest':m,'source':selected,'held_outputs_written':False,'context_authority_issued':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':m,'freeze':f,'source':selected,'file_count':len(files),'full_port_complete':False},sort_keys=True))
