"""Narrow static and fictional-handler regression; no real signals or main."""
import ast
import hashlib
import json
from pathlib import Path

C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
v1p=C/'evidence/persistent-string-promotion-generation4-preservation-launcher-independent-source-v1/launch-reviewed-attempt01.py'
v2p=C/'evidence/persistent-string-promotion-generation4-preservation-root-source-v2/launch.py'
rp=C/'linux_job.py'
raw1=v1p.read_bytes();raw2=v2p.read_bytes();rawr=rp.read_bytes()
assert hashlib.sha256(raw1).hexdigest()=='26e41026d4f4fc71433f06cb11ab4399e7de32e6cbe25d13bcfff88ffa62bf64'
assert hashlib.sha256(raw2).hexdigest()=='c613d7493b69f80e09e46d55c91555fefd87b725590eb90cef1232f679a4b458'
assert hashlib.sha256(rawr).hexdigest()=='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'
t1=ast.parse(raw1);t2=ast.parse(raw2);tr=ast.parse(rawr)
handler=next(n for n in ast.walk(t2) if isinstance(n,ast.FunctionDef) and n.name=='interrupted')
original=next(n for n in ast.walk(tr) if isinstance(n,ast.FunctionDef) and n.name=='interrupted')
register=next(n for n in ast.walk(t2) if isinstance(n,ast.Expr) and isinstance(n.value,ast.Call) and ast.unparse(n.value.func)=='signal.signal')
run=next(n for n in ast.walk(t2) if isinstance(n,ast.Call) and ast.unparse(n.func)=="rn['run']")
cases=[]
def yes(name,value):
    assert value,name
    cases.append({'name':name,'passed':True})
yes('handler AST identical to pinned runner CLI',ast.dump(handler,include_attributes=False)==ast.dump(original,include_attributes=False))
yes('exact SIGTERM registration',ast.unparse(register)=='signal.signal(signal.SIGTERM, interrupted)')
yes('handler registered before direct runner call',handler.lineno<register.lineno<run.lineno)
class RemoveOnlyFix(ast.NodeTransformer):
    def visit_Import(self,node):
        node.names=[item for item in node.names if item.name!='signal'];return node
    def visit_FunctionDef(self,node):
        if node.name=='interrupted':return None
        return self.generic_visit(node)
    def visit_Expr(self,node):
        if isinstance(node.value,ast.Call) and ast.unparse(node.value.func)=='signal.signal':return None
        return self.generic_visit(node)
normalized=RemoveOnlyFix().visit(ast.parse(raw2))
yes('all other launcher AST unchanged',ast.dump(normalized,include_attributes=False)==ast.dump(t1,include_attributes=False))
class FictionalSignal:
    SIGTERM=15
    def __init__(self):self.registrations=[]
    def signal(self,number,callback):self.registrations.append((number,callback))
fake=FictionalSignal();scope={'signal':fake}
exec(compile(ast.Module(body=[handler,register],type_ignores=[]),'<handler only with fictional signal object>','exec'),scope)
yes('fictional registration selects exact handler',fake.registrations==[(15,scope['interrupted'])])
try:fake.registrations[0][1](15,None)
except InterruptedError as error:yes('handler raises cleanup-compatible exception',str(error)=='received signal 15')
else:raise AssertionError('handler did not interrupt')
yes('no main or run selected for fictional execution',set(scope)-{'__builtins__'}=={'signal','interrupted'})
print(json.dumps({'schema':'generation4_preservation_launcher_v2_delta_regression_v1',
 'source_sha256':hashlib.sha256(raw2).hexdigest(),'superseded_source_sha256':hashlib.sha256(raw1).hexdigest(),
 'runner_sha256':hashlib.sha256(rawr).hexdigest(),'check_count':len(cases),'checks':cases,'all_passed':True,
 'real_signal_handler_registered':False,'real_main_or_runner_invoked':False,'live_proc_resource_lock_or_payload_access':False,
 'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
