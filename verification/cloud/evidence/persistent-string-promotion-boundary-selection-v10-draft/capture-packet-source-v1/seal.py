"""Freeze held capture source packet only; never place generated candidate buffers."""
import hashlib,json
from pathlib import Path
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v10-draft/capture-packet-source-v1');files={}
def add(p,h=None):
 p=Path(p);raw=p.read_bytes();d=hashlib.sha256(raw).hexdigest();assert h is None or h==d
 assert len(raw)<=32*2**20;assert str(p)not in files or files[str(p)]==d;files[str(p)]=d;return raw
source=add(H/'build.py','39fba8d1d8358ec4d28ea47c0f87941eb549a281ca401d2d36d3683b7ebcc6c9')
ns={'__name__':'_held_capture_seal','__file__':str(H/'build.py')};exec(compile(source,str(H/'build.py'),'exec'),ns)
for ref in [*ns['FIXED'].values(),*ns['BASELINES'].values()]:add(ref['path'],ref['sha256'])
binder={'__name__':'_held_binder_seal','__file__':ns['FIXED']['binder']['path']}
exec(compile(add(binder['__file__'],ns['FIXED']['binder']['sha256']),binder['__file__'],'exec'),binder)
for ref in binder['FIXED'].values():add(ref['path'],ref['sha256'])
known=json.loads(add(ns['FIXED']['known_parameters']['path'],ns['FIXED']['known_parameters']['sha256']))
for ref in known['dependencies'].values():
 if ref is not None:add(ref['path'],ref['sha256'])
downstream={'__name__':'_held_downstream_seal','__file__':ns['FIXED']['downstream']['path']}
exec(compile(add(downstream['__file__'],ns['FIXED']['downstream']['sha256']),downstream['__file__'],'exec'),downstream)
for ref in (downstream['SUMMARY_SOURCE'],downstream['POLICY']):add(ref['path'],ref['sha256'])
D=Path(ns['D']);C=Path(ns['C'])
for p in [D/'binding-source-v1/test_build_v2.py',D/'binding-source-v1/build.py',C/'persistent-string-promotion-recovery-root-source-review-v13.json',C/'persistent-string-promotion-recovery-independent-source-review-v13.json']:add(p)
for name in ('test_build.py','source-checks.json','tests-tool-return.json','CONTRACT.md','PARAMETERS.pending.json','seal.py'):add(H/name)
report=json.loads((H/'source-checks.json').read_bytes());assert report['check_count']==213 and report['held_output_files_written']is report['actual_root_observation_used']is False
manifest={'schema':'promotion_v13_held_capture_packet_source_manifest_v1','files':dict(sorted(files.items())),'file_count':len(files),'source':{'path':str(H/'build.py'),'sha256':files[str(H/'build.py')]},'author_check_count':213,'actual_sources_placed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
def write(p,value):
 with p.open('x')as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')
 return {'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
m=write(H/'manifest.json',manifest)
f=write(H/'freeze.json',{'schema':'promotion_v13_held_capture_packet_source_freeze_v1','manifest':m,'source':manifest['source'],'actual_sources_placed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':m,'freeze':f,'file_count':len(files),'full_port_complete':False},sort_keys=True))
