"""Pure lexical-label regressions; never read the actual Python alias or binary."""
import ast,copy,hashlib,json
from pathlib import Path,PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v9'
old=(E/'launch-persistent-string-promotion-actual-v8.py').read_bytes();assert hashlib.sha256(old).hexdigest()=='8618c9df51015b1215d8d374a443c88be3937d981ea8123d6562c7b98ecffcc1'
outer=(E/'launch-persistent-string-promotion-actual-v9.py').read_bytes();helper=(H/'observed_input_closure.py').read_bytes()
scope={'Path':PurePosixPath}
require=next(n for n in ast.parse(old).body if isinstance(n,ast.FunctionDef)and n.name=='require')
exec(compile(ast.Module(body=[require],type_ignores=[]),'<unchanged V6 require>','exec'),scope)
exec(compile(helper,'<shared closure source>','exec'),scope)
alias=scope['V9_PYTHON_ALIAS'];canonical=scope['V9_PYTHON_CANONICAL'];digest=scope['V9_PYTHON_SHA'];gate=PurePosixPath('/fictional/gate');ordinary='/fictional/source'
validate=scope['v9_validate_observed_input_closure']
class Snapshot:
    def __init__(self):self.files={canonical:digest,alias:digest,ordinary:'1'*64,str(gate):'2'*64};self.targets={p:p for p in self.files};self.targets[alias]=canonical;self.lexical={p:p for p in self.files};self.binds=[]
    def bind(self,p):self.binds.append(p);return PurePosixPath(self.lexical[p]),PurePosixPath(self.targets[p])
def fixture():return Snapshot(),{canonical:digest,ordinary:'1'*64}
cases=[]
def case(name,accept,fn):
    try:fn()
    except (ValueError,KeyError,TypeError,AttributeError)as error:
        if accept:raise
        cases.append({'name':name,'accepted':False,'error':str(error)})
    else:
        assert accept,name+' unexpectedly passed';cases.append({'name':name,'accepted':True})
old_preflight=next(n for n in ast.parse(old).body if isinstance(n,ast.FunctionDef)and n.name=='preflight_v7')
old_loop=next(n for n in old_preflight.body if isinstance(n,ast.For)and ast.unparse(n.target)=='(path, digest)'and ast.unparse(n.iter)=='snapshot.files.items()')
def old_refusal():
    s,p=fixture();ns={**scope,'snapshot':s,'canonical':gate,'gate':{'input_refs':p}}
    exec(compile(ast.Module(body=[old_loop],type_ignores=[]),'<exact frozen V8 loop>','exec'),ns)
case('frozen V8 exact loop rejects canonical-only map with historical alias observation',False,old_refusal)
def positive():
    s,p=fixture();before=copy.deepcopy(s.files);pins=copy.deepcopy(p);validate(s,gate,p)
    assert s.files==before and p==pins and str(gate)not in s.binds and set(s.binds)=={canonical,alias,ordinary}
case('exact fixed alias accounted without rewriting either map or rebinding gate',True,positive)
mutations=[
 ('wrong observed alias hash',lambda s,p:s.files.__setitem__(alias,'f'*64)),
 ('missing canonical observation despite canonical pin',lambda s,p:s.files.pop(canonical)),
 ('wrong canonical observed hash',lambda s,p:s.files.__setitem__(canonical,'e'*64)),
 ('missing canonical gate pin',lambda s,p:p.pop(canonical)),
 ('wrong canonical gate pin',lambda s,p:p.__setitem__(canonical,'d'*64)),
 ('alias added to canonical gate map',lambda s,p:p.__setitem__(alias,digest)),
 ('wrong known alias target',lambda s,p:s.targets.__setitem__(alias,'/fictional/other')),
 ('wrong known alias lexical label',lambda s,p:s.lexical.__setitem__(alias,canonical)),
 ('canonical observation itself redirects',lambda s,p:s.targets.__setitem__(canonical,'/fictional/other')),
 ('ordinary observation redirects despite matching lexical pin',lambda s,p:s.targets.__setitem__(ordinary,'/fictional/other')),
 ('ordinary lexical label changes',lambda s,p:s.lexical.__setitem__(ordinary,'/fictional/other')),
 ('ordinary observed input omitted',lambda s,p:p.pop(ordinary)),
 ('ordinary observed digest differs',lambda s,p:p.__setitem__(ordinary,'9'*64)),
 ('unrecognized alias with its own gate pin',lambda s,p:(s.files.__setitem__('/fictional/alias','3'*64),s.targets.__setitem__('/fictional/alias',ordinary),s.lexical.__setitem__('/fictional/alias','/fictional/alias'),p.__setitem__('/fictional/alias','3'*64))),
 ('noncanonical observation spelling',lambda s,p:(s.files.__setitem__('/fictional/../source','1'*64),p.__setitem__('/fictional/../source','1'*64))),
]
for name,change in mutations:
    def run(change=change):s,p=fixture();change(s,p);validate(s,gate,p)
    case(name,False,run)
def plain():
    s,p=fixture();s.files.pop(alias);validate(s,gate,p)
case('canonical observations need no alias normalization',True,plain)
def gate_only():
    s,p=fixture();s.files={str(gate):'2'*64};validate(s,gate,{})
case('unchanged canonical gate-file exception',True,gate_only)
case('non-dictionary input map refused',False,lambda:validate(fixture()[0],gate,[]))
def wrong_observed():s,p=fixture();s.files=[];validate(s,gate,p)
case('non-dictionary observation map refused',False,wrong_observed)
helper_ast=ast.parse(helper);outer_ast=ast.parse(outer)
helper_def=next(n for n in helper_ast.body if isinstance(n,ast.FunctionDef));outer_def=next(n for n in outer_ast.body if isinstance(n,ast.FunctionDef)and n.name==helper_def.name)
assert ast.dump(helper_def,include_attributes=False)==ast.dump(outer_def,include_attributes=False)
cases.append({'name':'actual assembled outer uses exact shared function AST','accepted':True})
preflight=next(n for n in outer_ast.body if isinstance(n,ast.FunctionDef)and n.name=='preflight_v7');statements=[ast.unparse(n)for n in preflight.body]
closure_index=statements.index("v9_validate_observed_input_closure(snapshot, canonical, gate['input_refs'])")
assert closure_index<next(i for i,s in enumerate(statements)if "frame['modules']['recovery']['validate']"in s)
assert statements[-2].startswith('if any(')and 'snapshot.finish()'in '\n'.join(statements[:closure_index+15])
cases.append({'name':'shared closure precedes full recovery validation; final physical finish preserved','accepted':True})
result={'schema':'persistent_string_promotion_v9_observed_closure_fictional_checks_v1','checks':cases,'check_count':len(cases),'all_passed':True,'actual_alias_binary_or_payload_read':False,'actual_guard_outer_or_compiler_invoked':False,'proof_acceptance':False,'full_port_complete':False}
print(json.dumps(result,sort_keys=True,indent=2))
