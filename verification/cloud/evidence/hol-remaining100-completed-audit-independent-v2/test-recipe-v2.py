"""Pure source/argv binding checks. No command from the recipe is executed."""
from pathlib import Path
import ast,copy,hashlib,json,types,sys
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
O=C/'evidence/hol-remaining100-completed-audit-source-v2'
rp=C/'hol-remaining100-completed-audit-launch-recipe-v2.json'
recipe=json.loads(rp.read_bytes());binder=(O/'bind-launch-template.py').read_text();ns={}
exec(compile(binder,str(O/'bind-launch-template.py'),'exec'),ns)
results=[]
def bindings():
    names=['root_activation','root_recovery_certificate','root_source_review','independent_recovery_review','producer_result','producer_ledger']
    paths={k:str(C/'evidence'/('fictional-'+k+'.json'))for k in names}
    paths['root_recovery_certificate']=recipe['late_binding_contract']['recovery_certificate_path']
    for k in ['producer_result','producer_ledger']:paths[k]=recipe['late_binding_contract'][k+'_path']
    b={k:{'path':p,'sha256':'1'*64}for k,p in paths.items()}
    refs=[{'path':f'/fictional/receipt-{i}.json','sha256':'2'*64}for i in range(106)]
    b.update(ordered_receipt_refs=refs,late_bound_input_pins={**{p:'1'*64 for p in paths.values()},
          **{r['path']:r['sha256']for r in refs},str(rp):hashlib.sha256(rp.read_bytes()).hexdigest()})
    return b
def case(name,change=lambda b:None,expected=True):
    b=bindings();change(b)
    try:
        r=ns['instantiate'](recipe,b)
        accepted=r['actual_session']is None and r['launchable']is False and r['proof_acceptance']is False and r['full_port_complete']is False
        assert r['command_argv'][:5]==recipe['runner_command_prefix']
        assert r['guard_command_argv'][:5]==recipe['guard_command_prefix']
        assert r['guard_command_argv'][-4:]==['--activation',b['root_activation']['path'],'--activation-sha256',b['root_activation']['sha256']]
        error=None
    except Exception as e:accepted=False;error=type(e).__name__+': '+str(e)
    results.append({'name':name,'expected_accept':expected,'actual_accept':accepted,'pass':expected==accepted,'error':error})
case('concrete fictional source binding only')
for k in bindings():case('missing binding '+k,lambda b,k=k:b.pop(k),False)
case('missing recipe self anchor',lambda b:b['late_bound_input_pins'].pop(str(rp)),False)
case('incomplete106',lambda b:b['ordered_receipt_refs'].pop(),False)
case('duplicate receipt',lambda b:b['ordered_receipt_refs'].__setitem__(105,b['ordered_receipt_refs'][0]),False)
case('receipt pin omitted',lambda b:b['late_bound_input_pins'].pop(b['ordered_receipt_refs'][52]['path']),False)
case('fixed input substituted',lambda b:b['late_bound_input_pins'].__setitem__(next(iter(recipe['fixed_input_pins_except_recipe'])),'f'*64),False)
case('wrong certificate path',lambda b:b['root_recovery_certificate'].__setitem__('path','/fictional/other'),False)
case('activation outside evidence',lambda b:b['root_activation'].__setitem__('path','/fictional/activation'),False)
case('activation malformed hash',lambda b:b['root_activation'].__setitem__('sha256','ABC'),False)
case('unknown binding',lambda b:b.__setitem__('execute',True),False)

# Loader execution is mocked after parsing. Both regular byte reads, compile
# and exec are replaced; no selected interpreter or script is actually opened.
for kind in ['runner','guard']:
    source=recipe[kind+'_command_prefix'][-1];tree=ast.parse(source)
    body=[n for n in tree.body if not isinstance(n,(ast.Import,ast.ImportFrom,ast.FunctionDef))]
    target=recipe[kind]
    class P:
        def __init__(self,p):self.p=str(p)
        def __str__(self):return self.p
        def __eq__(self,o):return isinstance(o,P)and self.p==o.p
        def resolve(self,strict=True):return self
    def test(mode):
        calls=[];flags=types.SimpleNamespace(isolated=1,ignore_environment=1,no_user_site=1,optimize=0)
        if mode in ['isolated','ignore_environment','no_user_site']:setattr(flags,mode,0)
        if mode=='optimize':flags.optimize=1
        fake_sys=types.SimpleNamespace(flags=flags,dont_write_bytecode=mode!='bytecode',
                                      executable=recipe['python']['path']if mode!='interpreter'else'/wrong')
        variables={'PYTHONPATH':'secret-value'}if mode=='override'else{}
        def read(path,digest):
            calls.append(('read',str(path),digest))
            if mode=='target-hash'and str(path)==target['path']:raise ValueError('fictional bad target hash')
            return b'checked-exact-target'if str(path)==target['path']else b'checked-python'
        def compile_fake(content,filename,mode,**kw):
            calls.append(('compile',content,filename,kw));return content
        def exec_fake(content,globals):calls.append(('exec',content,globals['__file__']))
        env={'Path':P,'sys':fake_sys,'os':types.SimpleNamespace(environ=variables),
             'require':ns['require'],'regular_bytes':read,'compile':compile_fake,'exec':exec_fake}
        try:
            exec(compile(ast.Module(body=body,type_ignores=[]),'<fictional-loader>','exec'),env)
            good=calls[-1]==('exec',b'checked-exact-target',target['path'])
            error=None
        except Exception as e:good=False;error=type(e).__name__+': '+str(e)
        wanted=mode=='pass'
        results.append({'name':kind+' loader '+mode,'expected_accept':wanted,'actual_accept':good,
                        'pass':good==wanted,'error':error})
    for mode in ['pass','isolated','ignore_environment','no_user_site','optimize','bytecode','interpreter','override','target-hash']:test(mode)

report={'schema':'hol_remaining100_completed_audit_recipe_pure_tests_v2','cases':len(results),
        'passed':sum(x['pass']for x in results),'positive':sum(x['expected_accept']for x in results),
        'negative':sum(not x['expected_accept']for x in results),'results':results,
        'recipe_sha256':hashlib.sha256(rp.read_bytes()).hexdigest(),'actual_loader_runner_guard_or_auditor_executed':False,
        'all_runtime_file_bytes_flags_modules_and_environment_fictional':True,'proof_acceptance':False,'full_port_complete':False}
out=C/'evidence/hol-remaining100-completed-audit-independent-v2/reproduced-recipe';out.mkdir(exist_ok=False);(out/'result.json').open('x').write(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({k:report[k]for k in ('cases','passed','positive','negative','recipe_sha256')}))
if report['passed']!=report['cases']:raise SystemExit(1)
