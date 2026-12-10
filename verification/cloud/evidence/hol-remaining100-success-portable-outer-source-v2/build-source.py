"""Source-only two-path successor; no actual activation or operational reads."""
import ast,difflib,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
OLD=E/'hol-remaining100-success-portable-outer-source-v1';NEW=E/'hol-remaining100-success-portable-outer-source-v2'
PIN='dfd0c858460f8e733dcf13953a931dbe94e0fb1e6768116646aee34c11dce0f0'
def sha(raw):return hashlib.sha256(raw).hexdigest()
def put(p,b):
    with p.open('xb')as f:f.write(b)
    return {'path':str(p),'sha256':sha(b)}
def save(p,v):return put(p,(json.dumps(v,sort_keys=True,indent=2)+'\n').encode())
old=(OLD/'launcher.py').read_bytes();assert sha(old)==PIN
source=old.decode()
changes=[("SELF = E / 'hol-remaining100-success-portable-outer-source-v1/launcher.py'","SELF = E / 'hol-remaining100-success-portable-outer-source-v2/launcher.py'"),("REVIEW = C / 'hol-remaining100-success-portable-outer-root-disposition-v1.json'","REVIEW = C / 'hol-remaining100-success-portable-outer-root-disposition-v2.json'")]
for before,after in changes:assert source.count(before)==1;source=source.replace(before,after)
before=ast.parse(old);after=ast.parse(source)
def stable(tree):
    return ast.dump(ast.Module(body=[n for n in tree.body if not(isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id in ('SELF','REVIEW')for t in n.targets))],type_ignores=[]),include_attributes=False)
assert stable(before)==stable(after)
functions=[n.name for n in before.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))];assert len(functions)==17
outer=put(NEW/'launcher.py',source.encode())
old_template=json.loads((OLD/'root-disposition-template.json').read_bytes());assert len(old_template)==12 and len(old_template['checked_files'])==9
disposition=json.loads(json.dumps(old_template));disposition['checked_files'][outer['path']]=outer['sha256']
assert len(disposition['checked_files'])==10 and all(disposition['checked_files'][p]==d for p,d in old_template['checked_files'].items())
save(NEW/'root-disposition-template.json',disposition)
command=json.loads((OLD/'outer-command-template.json').read_bytes());argv=command['argv'];assert len(argv)==9 and argv[5]==str(OLD/'launcher.py')and argv[6]==argv[7]==PIN and argv[8]is None
argv[5]=outer['path'];argv[6]=argv[7]=outer['sha256'];command['root_disposition_path']=str(C/'hol-remaining100-success-portable-outer-root-disposition-v2.json')
save(NEW/'outer-command-template.json',command)
put(NEW/'exact-source-dispatch-guard.py.txt',(OLD/'exact-source-dispatch-guard.py.txt').read_bytes())
put(NEW/'outer-delta.diff',''.join(difflib.unified_diff(old.decode().splitlines(True),source.splitlines(True),fromfile=str(OLD/'launcher.py'),tofile=outer['path'])).encode())
save(NEW/'conservation.json',{'schema':'hol_remaining100_success_portable_outer_conservation_v2','base':{'path':str(OLD/'launcher.py'),'sha256':PIN},'successor':outer,'only_changed_assignments':['SELF','REVIEW'],'all_other_module_AST_identical':True,'unchanged_functions':functions,'unchanged_function_count':17,'original_template_pins_preserved':9,'successor_template_pin_count':10,'required_disposition_pins':9,'disposition_field_count':12,'command_argument_count':9,'actual_metadata_read':False,'actual_operational_execution':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'outer':outer,'unchanged_functions':17,'exact_path_changes':2,'template_pins':10,'actual_operational_execution':False,'proof_acceptance':False,'full_port_complete':False}))
