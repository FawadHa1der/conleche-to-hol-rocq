"""Generation-only final-absence successor; no actual preparation or scan."""
import ast,difflib,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';OLD=E/'persistent-string-promotion-final-absence-source-v2';H=E/'persistent-string-promotion-final-absence-source-v3'
def read(p,d):
 b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==d;return b

def put(p,b):p.open('xb').write(b);return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
def save(p,o):return put(p,(json.dumps(o,sort_keys=True,indent=2)+'\n').encode())
base=read(OLD/'collector.py','423b0228894163350559e8e8160626582ed82ccd6caeae52696c9f31e00559ac');source=base.decode()
changes={"SELF=E/'persistent-string-promotion-final-absence-source-v2/collector.py'":"SELF=E/'persistent-string-promotion-final-absence-source-v3/collector.py'","OUT=E/'persistent-string-promotion-final-absence-v1'":"OUT=E/'persistent-string-promotion-final-absence-v2'","ACTIVATION=C/'persistent-string-promotion-final-absence-root-disposition-v2.json'":"ACTIVATION=C/'persistent-string-promotion-final-absence-root-disposition-v3.json'","ROOT_REVIEW=C/'persistent-string-promotion-final-absence-root-source-review-v2.json'":"ROOT_REVIEW=C/'persistent-string-promotion-final-absence-root-source-review-v3.json'","PREPARED=E/'persistent-string-promotion-boundary-bindings-v8/preparation-result.json'":"PREPARED=E/'persistent-string-promotion-boundary-bindings-v9/preparation-result.json'","HISTORY=E/'persistent-string-promotion-boundary-bindings-v8/post-disposition-history.json'":"HISTORY=E/'persistent-string-promotion-boundary-bindings-v9/post-disposition-history.json'","RECOVERY=E/'persistent-string-promotion-recovery-gate-source-v8/recovery_operational_v8.py'":"RECOVERY=E/'persistent-string-promotion-recovery-gate-source-v9/recovery_operational_v9.py'"}
for before,after in changes.items():assert source.count(before)==1;source=source.replace(before,after)
a=ast.parse(base);b=ast.parse(source);assert len(a.body)==len(b.body);changed=[]
for x,y in zip(a.body,b.body):
 if ast.dump(x)!=ast.dump(y):
  assert isinstance(x,ast.Assign)and isinstance(y,ast.Assign)and len(x.targets)==len(y.targets)==1 and isinstance(x.targets[0],ast.Name)and x.targets[0].id==y.targets[0].id
  changed.append(x.targets[0].id)
assert set(changed)=={'SELF','OUT','ACTIVATION','ROOT_REVIEW','PREPARED','HISTORY','RECOVERY'}
functions=[n.name for n in b.body if isinstance(n,ast.FunctionDef)];assert len(functions)==10
helper=E/'persistent-string-promotion-recovery-gate-source-v9/recovery_operational_v9.py';read(helper,'bf174f0efc624744185db32f75a1abc375f6d8d6386eec45a5123e1ed75a4204')
collector=put(H/'collector.py',source.encode())
loader=read(OLD/'exact-source-dispatch-guard.py.txt','3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694');put(H/'exact-source-dispatch-guard.py.txt',loader)
request=json.loads(read(OLD/'root-disposition-template.json','635f588511f429c23a7dd246f33b5592ec6dff8c4d553c7d770dd55b60825c9e'));assert len(request)==10
request['source']=collector;request['root_source_review']['path']=str(C/'persistent-string-promotion-final-absence-root-source-review-v3.json');request['prepared_result']['path']=str(E/'persistent-string-promotion-boundary-bindings-v9/preparation-result.json')
save(H/'root-disposition-template.json',request)
command=json.loads(read(OLD/'command-template.json','deb3d6ecd0fcd315f878ca82da035735312042560e5be15939ddd4aa3d5c1c4b'));assert len(command['argv'])==9 and command['argv'][8]is None
command['argv'][5]=collector['path'];command['argv'][6]=command['argv'][7]=collector['sha256'];command['root_disposition_path']=str(C/'persistent-string-promotion-final-absence-root-disposition-v3.json')
save(H/'command-template.json',command)
put(H/'collector-delta.diff',''.join(difflib.unified_diff(base.decode().splitlines(True),source.splitlines(True),fromfile=str(OLD/'collector.py'),tofile=collector['path'])).encode())
save(H/'conservation.json',{'schema':'persistent_string_promotion_final_absence_generation_conservation_v3','baseline':{'path':str(OLD/'collector.py'),'sha256':hashlib.sha256(base).hexdigest()},'source':collector,'changed_path_assignments':changed,'all10_function_ASTs_identical':True,'unchanged_functions':functions,'all_remaining_module_AST_identical':True,'byte_identical_recovery_helper':{'path':str(helper),'sha256':'bf174f0efc624744185db32f75a1abc375f6d8d6386eec45a5123e1ed75a4204'},'all_actual_schemas_unchanged':True,'actual_scan_performed':False,'proof_acceptance':False,'full_port_complete':False})
test=read(OLD/'test-fictional.py','10ce0fff176bce93e8b8ae3b01c0c0f48e10c7051e6ea5575861852e9a4db1f6').decode();assert test.count('persistent-string-promotion-final-absence-source-v2')==1
test=test.replace('persistent-string-promotion-final-absence-source-v2','persistent-string-promotion-final-absence-source-v3');put(H/'test-fictional.py',test.encode())
print(json.dumps({'source':collector,'changed_assignments':changed,'unchanged_function_count':10,'actual_schemas_unchanged':True,'actual_scan_performed':False,'proof_acceptance':False,'full_port_complete':False}))
