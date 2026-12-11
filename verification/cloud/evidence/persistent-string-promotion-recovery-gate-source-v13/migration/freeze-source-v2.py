import pathlib,hashlib,json,ast
R=pathlib.Path('/workspace/conleche-to-hol-rocq')
H=R/'verification/cloud/evidence/persistent-string-promotion-recovery-gate-source-v13/migration'
sha=lambda b:hashlib.sha256(b).hexdigest()
files={}
def add(p,expected=None):
 p=pathlib.Path(p); assert p.is_relative_to(R/'verification/cloud'); b=p.read_bytes(); assert len(b)<=16*1024*1024; h=sha(b); assert expected is None or h==expected
 assert str(p) not in files or files[str(p)]==h
 files[str(p)]=h
 return b
for sub in ('draft01','draft02'):
 for p in sorted((H/sub).iterdir()):
  assert p.is_file(); add(p)
for p in [H/'draft01/source-checks.json',H/'draft02/static-checks.json',H/'draft02/source-generation.json']:
 x=json.loads(p.read_bytes())
 for key in ('checked_files','checked_source_metadata'):
  for name,h in x.get(key,{}).items(): add(name,h)
old=(H/'draft01/source_migration_v13.draft.py').read_text()
new=(H/'draft02/source_migration_v13.draft.py').read_text()
def defs(s): return {n.name:ast.get_source_segment(s,n) for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
assert defs(old)==defs(new) and len(defs(new))==32
assert json.loads((H/'draft02/static-checks.json').read_bytes())['check_count']==27
manifest={'schema':'persistent_string_promotion_v13_migration_source_manifest_v1','files':files,'source':{'path':str(H/'draft02/source_migration_v13.draft.py'),'sha256':sha(new.encode())},'files_count':len(files),'scope':'Frozen concrete source and bounded source/JSON checks; no runtime or payload acceptance.','execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
def emit(name,x):
 p=H/name; b=(json.dumps(x,indent=2,sort_keys=True)+'\n').encode()
 with p.open('xb') as f:f.write(b)
 return {'path':str(p),'sha256':sha(b)}
m=emit('source-manifest.json',manifest)
f=emit('source-freeze.json',{'schema':'persistent_string_promotion_v13_migration_source_freeze_v1','manifest':m,'selected_source':manifest['source'],'file_count':len(files),'all32_definition_bytes_conserved':True,'held_fixture_checks':736,'completed_static_fixture_checks':27,'payload_integrity_claimed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':m,'freeze':f,'count':len(files)},sort_keys=True))
