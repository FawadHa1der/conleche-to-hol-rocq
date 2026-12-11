"""Seal the V8 pending source component, not a runtime issuer."""
from pathlib import Path
import datetime,hashlib,json,stat
H=Path(__file__).parent;E=H.parent;C=E.parent
F={'actual_capsule_or_request_created':False,'current_process_absence_observed':False,'actual_runtime_operations':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
def sha(b):return hashlib.sha256(b).hexdigest()
def ref(p,h):return {'path':str(p),'sha256':h}
def read(p):
 s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1 and p.resolve()==p and s.st_size<=16*2**20
 b=p.read_bytes();z=p.lstat();assert(s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)==(z.st_ino,z.st_size,z.st_mtime_ns,z.st_ctime_ns);return b
assert sha(read(H/'adapt.py'))=='7c70eb6ff53e066d4881dcd8f2684ec146f29ebeb72e6faa39375c18f4b6d9ba'
params=json.loads(read(H/'PARAMETERS.templates-known.json'));assert sorted(k for k,v in params['descriptors'].items()if v['sha256']is None)==['boundary_source_root_review','writer_source_root_review']
for name in ('issue-capsule.candidate.py','confirm-boundary.candidate.py','source-generation.json','manifest.json','freeze.json'):assert not(H/name).exists()and not(H/name).is_symlink()
fixture=json.loads(read(H/'pure-fixture-results.json'));assert(fixture['total'],fixture['positive'],fixture['refusal'])==(89,37,52)
files={str(p):sha(read(p))for p in sorted(H.iterdir())if p.is_file()};external={}
for name,h in {'issue-capsule.py':'d660c63f7406089f285ed070e5b63781d21bd4f9ff474e3862238bc4b0d35e22','confirm-boundary.py':'c9ee106db2d8807a21519c892d885a51051745293d23070825fe95e1e2701ce8'}.items():
 p=E/'persistent-string-promotion-final-boundary-review-root-launch-v7'/name;assert sha(read(p))==h;external[str(p)]=h
p=C/'persistent-string-promotion-final-boundary-v7-root-refusal-disposition-v1.json';assert sha(read(p))=='f7d1b81f79f473fa73b14262b873c6b5c0a1954af84c570ef2889681c1ca06b0';external[str(p)]='f7d1b81f79f473fa73b14262b873c6b5c0a1954af84c570ef2889681c1ca06b0'
support=json.loads(read(H/'template-parameter-support.json'))
for path,h in support['checked_template_metadata_files'].items():assert sha(read(Path(path)))==h;external[path]=h
def save(name,value):
 b=(json.dumps(value,indent=2,sort_keys=True)+'\n').encode();p=H/name
 with p.open('xb')as f:f.write(b)
 return ref(p,sha(b))
manifest=save('component-manifest.json',{'schema':'persistent_string_promotion_boundary_root_launch_v8_component_manifest_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'files':files,'file_count':len(files),'checked_external_source_metadata':external,'generator':ref(H/'adapt.py',files[str(H/'adapt.py')]),'latest_template_known_parameters':ref(H/'PARAMETERS.templates-known.json',files[str(H/'PARAMETERS.templates-known.json')]),'remaining_unknown_roles':['boundary_source_root_review','writer_source_root_review'],'source_component_only':True,'runtime_candidates_generated':False,**F})
freeze=save('component-freeze.json',{'schema':'persistent_string_promotion_boundary_root_launch_v8_component_freeze_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'manifest':manifest,'file_count':len(files),'source_component_review_ready':True,'runtime_candidates_generated':False,'final_runtime_source_freeze_issued':False,'remaining_roots_explicit_null_in_parameter_template':True,'final_specialization_requires_real_root_anchors':True,'actual_seal_tool_return_outside_manifest':str(H/'component-seal-tool-return.json'),**F})
print(json.dumps({'manifest':manifest,'freeze':freeze,'files':len(files),'external_source_metadata':len(external),'runtime_candidates_generated':False,'remaining_unknown_roles':['boundary_source_root_review','writer_source_root_review']},sort_keys=True))
