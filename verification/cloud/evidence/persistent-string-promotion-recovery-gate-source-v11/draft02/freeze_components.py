"""Freeze owned source and metadata files only; do not dereference runtime input maps."""
import ast,hashlib,json,stat
from pathlib import Path
H=Path(__file__).resolve().parent
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
files={}
for p in sorted(H.iterdir()):
 if p.name in ('component-manifest.json','component-freeze.json','component-freeze-tool-return.json'):continue
 assert p.is_file() and not p.is_symlink() and p.stat().st_nlink==1,p
 files[str(p)]={'sha256':digest(p),'bytes':p.stat().st_size}
for n in ('source_migration_v11.draft.py','recovery_operational_v11.draft.py'):
 t=ast.parse((H/n).read_bytes());names=[x.name for x in t.body if isinstance(x,(ast.FunctionDef,ast.ClassDef))];assert len(names)==len(set(names))
def save(n,d):
 p=H/n
 with p.open('x')as f:json.dump(d,f,sort_keys=True,indent=2);f.write('\n')
 return {'path':str(p),'sha256':digest(p)}
manifest=save('component-manifest.json',{'schema':'promotion_v11_draft02_component_manifest_v1','files':files})
freeze=save('component-freeze.json',{'schema':'promotion_v11_draft02_component_freeze_v1','manifest':manifest,
 'component_files':len(files),'component_bytes':sum(v['bytes']for v in files.values()),
 'migration':{'path':str(H/'source_migration_v11.draft.py'),'sha256':digest(H/'source_migration_v11.draft.py')},
 'helper':{'path':str(H/'recovery_operational_v11.draft.py'),'sha256':digest(H/'recovery_operational_v11.draft.py')},
 'author_fictional_checks':243,'finite_generation5_metadata_checks':6,'unresolved_static_bindings':[],
 'runtime_gate_absence_boundary_required_in_source':False,'production_guard_outer_materializer_generated':False,
 'actual_prepare_scan_archive_compiler_audit_executed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':manifest,'freeze':freeze,'component_files':len(files),'full_port_complete':False},sort_keys=True))
