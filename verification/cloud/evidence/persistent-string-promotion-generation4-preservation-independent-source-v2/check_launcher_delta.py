"""Pure AST successor check. No launcher function is invoked."""
import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence';H=Path(__file__).parent
oldp=E/'persistent-string-promotion-generation4-preservation-root-source-v2/launch.py';newp=E/'persistent-string-promotion-generation4-preservation-root-source-v3/launch.py'
oldh='c613d7493b69f80e09e46d55c91555fefd87b725590eb90cef1232f679a4b458';newh='ba2918b90e62f005d1d308470dfb178a32b76b49c274ac04c195fbfec6635939'
oldraw=oldp.read_bytes();newraw=newp.read_bytes();assert hashlib.sha256(oldraw).hexdigest()==oldh and hashlib.sha256(newraw).hexdigest()==newh
changes={('str','evidence/persistent-string-promotion-generation4-preservation-source-v1'):'evidence/persistent-string-promotion-generation4-preservation-source-v2',('str','evidence/persistent-string-promotion-generation4-preservation-actual-v1'):'evidence/persistent-string-promotion-generation4-preservation-actual-v2',('str','persistent-string-promotion-generation4-preservation-root-source-review-v1.json'):'persistent-string-promotion-generation4-preservation-root-source-review-v2.json',('str','complete349/25 history'):'complete350/29 history',('int',349):350,('int',25):29,('str','/workspace/.proof-native/persistent-string-promotion-generation4-preservation-jobs-v1'):'/workspace/.proof-native/persistent-string-promotion-generation4-preservation-jobs-v2'}
observed=[]
class Update(ast.NodeTransformer):
    def visit_Constant(self,n):
        key=(type(n.value).__name__,n.value)
        if key in changes:observed.append({'line':n.lineno,'from':n.value,'to':changes[key]});return ast.copy_location(ast.Constant(value=changes[key]),n)
        return n
expected=Update().visit(ast.parse(oldraw));actual=ast.parse(newraw)
assert len(observed)==7 and ast.dump(expected,include_attributes=False)==ast.dump(actual,include_attributes=False)
oldmain=next(n for n in ast.parse(oldraw).body if isinstance(n,ast.FunctionDef)and n.name=='main');newmain=next(n for n in actual.body if isinstance(n,ast.FunctionDef)and n.name=='main')
handler=lambda n:next(x for x in ast.walk(n)if isinstance(x,ast.FunctionDef)and x.name=='interrupted')
assert ast.dump(handler(oldmain),include_attributes=False)==ast.dump(handler(newmain),include_attributes=False)
signal_calls=[n for n in ast.walk(newmain)if isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute)and isinstance(n.func.value,ast.Name)and n.func.value.id=='signal'and n.func.attr=='signal']
assert len(signal_calls)==1 and ast.unparse(signal_calls[0])=='signal.signal(signal.SIGTERM, interrupted)'
run=next(n for n in ast.walk(newmain)if isinstance(n,ast.Call)and isinstance(n.func,ast.Subscript)and isinstance(n.func.value,ast.Name)and n.func.value.id=='rn'and isinstance(n.func.slice,ast.Constant)and n.func.slice.value=='run')
assert signal_calls[0].lineno<run.lineno
result={'schema':'promotion_generation4_preservation_launcher_v3_independent_static_delta_v1','old_source':{'path':str(oldp),'sha256':oldh},'new_source':{'path':str(newp),'sha256':newh},'seven_changed_AST_literals':observed,'all_remaining_AST_identical':True,'SIGTERM_cleanup_handler_unchanged_and_registered_before_run':True,'runtime_required_groups':350,'runtime_required_controls':29,'worker_retained_history_requirements_unchanged':{'groups':349,'controls':25},'archive_destination_remains_failure_v4':True,'actual_launcher_or_helper_invoked':False,'archive_payload_process_resource_lock_operations':False,'source_review_passed_for_literal_delta':True,'proof_acceptance':False,'full_port_complete':False}
out=H/'launcher-v3-delta.json'
with out.open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'report':str(out),'sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'literal_changes':7,'all_remaining_AST_identical':True,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
