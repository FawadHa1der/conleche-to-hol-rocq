"""Finite source/retained-inventory metadata checks; never dispatch operational code."""
import ast, base64, contextlib, copy, datetime, hashlib, io, json, math, re, stat, types
from pathlib import Path

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
E = C / 'evidence'
OUT = E / 'hol-remaining100-success-preservation-independent-v2'
OLD = E / 'hol-remaining100-success-preservation-source-v1'
NEW = E / 'hol-remaining100-success-preservation-outer-source-v2'
manifest_raw = (NEW / 'manifest.json').read_bytes()
assert hashlib.sha256(manifest_raw).hexdigest() == 'f247f52f3fc24750513df9c81ee4efadb041a0e549b0f3fa9effaee3062716f6'
pins = json.loads(manifest_raw)['checked_files']
assert len(pins) == 51

def source(path):
    path = str(path)
    assert path in pins, 'outside finite source/metadata whitelist'
    raw = Path(path).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == pins[path]
    return raw

def save(name, value):
    with (OUT / name).open('x') as f:
        json.dump(value, f, sort_keys=True, indent=2, allow_nan=False)
        f.write('\n')

for path in pins: source(path)
reproduced = []
namespaces = {}
for test, result_name in [
    (OLD / 'test-pure.py', 'reproduced-worker-results.json'),
    (NEW / 'test-inherited-outer-pure.py', 'reproduced-outer-results.json'),
    (NEW / 'test-boundary-pure.py', 'reproduced-boundary-results.json'),
]:
    tree = ast.parse(source(test), filename=str(test))
    writes = [n for n in tree.body if isinstance(n, ast.With)]
    assert len(writes) == 1 and len(writes[0].items) == 1
    call = writes[0].items[0].context_expr
    assert isinstance(call, ast.Call) and isinstance(call.func, ast.Attribute)
    assert call.func.attr == 'open' and [ast.literal_eval(a) for a in call.args] == ['x']
    original_target = ast.unparse(call.func.value)
    call.func.value = ast.parse('Path(' + repr(str(OUT / result_name)) + ')', mode='eval').body
    ast.fix_missing_locations(tree)
    with (OUT / ('adapted-' + test.name)).open('x') as f: f.write(ast.unparse(tree) + '\n')
    output = io.StringIO(); ns = {'__name__': 'independent_author_fixture_reproduction'}
    with contextlib.redirect_stdout(output):
        exec(compile(tree, str(test), 'exec', dont_inherit=True, optimize=0), ns)
    namespaces[test.name] = ns
    value = json.loads((OUT / result_name).read_bytes())
    reproduced.append({'source': {'path': str(test), 'sha256': pins[str(test)]},
        'sole_transformation': {'original_exclusive_output_target': original_target,
                                'new_exclusive_output_target': str(OUT / result_name)},
        'counts': value['counts'], 'total': value['total'], 'complete_stdout': output.getvalue()})
assert sum(x['total'] for x in reproduced) == 130
save('author-reproduction.json', {'schema': 'source_fixture_reproduction_v1', 'runs': reproduced,
    'total': 130, 'actual_operational_calls': False, 'proof_acceptance': False, 'full_port_complete': False})

counts = {'positive': 0, 'refusal': 0, 'structural': 0}; cases = []
def check(label, fn, refuse=False, structural=False):
    try: result = fn()
    except (ValueError, RuntimeError, KeyError, TypeError, AssertionError):
        assert refuse, label + ': unexpected refusal'
        counts['refusal'] += 1
    else:
        assert not refuse, label + ': unexpected acceptance'
        if structural: assert result, label
        counts['structural' if structural else 'positive'] += 1
    cases.append(label)

worker_tree = ast.parse(source(OLD / 'worker.py'))
outer_tree = ast.parse(source(NEW / 'launcher.py'))
old_tree = ast.parse(source(OLD / 'launcher.py'))
def definitions(tree):
    return {n.name:n for n in tree.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
worker_defs = definitions(worker_tree); outer_defs = definitions(outer_tree); old_defs = definitions(old_tree)
worker_ns = namespaces['test-pure.py']['ns']
worker_ns['math'] = math
for name in ('strict_json', 'check_padding'):
    exec(compile(ast.Module(body=[worker_defs[name]], type_ignores=[]), 'pure-worker-functions', 'exec'), worker_ns)
check('duplicate JSON refused', lambda: worker_ns['strict_json']('{"x":1,"x":2}'), True)
for raw in ('NaN', 'Infinity', '-Infinity', '1e999'):
    check('nonfinite JSON refused ' + raw, lambda raw=raw: worker_ns['strict_json'](raw), True)
check('finite JSON accepted', lambda: worker_ns['strict_json']('{"v":1.25}'))
check('fictional variable tar padding accepted', lambda: worker_ns['check_padding'](10240, bytes(2048), 8192))
check('fictional maximum tar padding accepted', lambda: worker_ns['check_padding'](20480, bytes(11264), 9216))
for label,args in [('nonzero padding',(10240, b'x'+bytes(2047),8192)),
                   ('short padding',(10240,bytes(512),9728)),
                   ('unaligned total',(10241,bytes(2049),8192)),
                   ('boolean total',(True,bytes(2048),0))]:
    check(label, lambda args=args: worker_ns['check_padding'](*args), True)
inventory = namespaces['test-pure.py']['inventory']; observation = namespaces['test-pure.py']['observation']
initial = json.loads(source(E/'hol-remaining100-success-preservation-inventory-v1/initial-census.json'))
union = json.loads(source(E/'hol-remaining100-success-preservation-inventory-v1/union-census-v2.json'))
files = {v['path']:v for v in inventory.values() if v['kind']=='file'}
check('finite inventory exact union file labels', lambda: set(files)==set(union['payload_files']), structural=True)
check('finite inventory exact twelve root labels', lambda: observation['roots']==initial['roots'], structural=True)
for path,children in initial['directory_membership'].items():
    assert sorted(v['path'] for v in inventory.values() if str(Path(v['path']).parent)==path)==children
check('all declared directory memberships match inventory labels', lambda: True, structural=True)
check('complete single-link byte census', lambda: len(files)==1518 and sum(v['size'] for v in files.values())==641464318 and all(v['nlink']==1 for v in files.values()), structural=True)
check('external legacy payloads exactly retained as dependency declarations', lambda: observation['external_old_payloads']==union['external_old_payloads']==worker_ns['EXTERNAL'] and not set(files)&set(worker_ns['EXTERNAL']), structural=True)
check('all106 receipt paths are finite inventory members', lambda: len([n for n in inventory if n.startswith('producer-evidence/') and n.endswith('/receipt.json')])==106, structural=True)
check('full replay byte row retained', lambda: any(v['size']==145236068 and v['sha256']==worker_ns['REPLAY_SHA'] for v in files.values()), structural=True)
for key in ('member_count','file_count','directory_count','file_bytes','hash_passes'):
    changed=copy.deepcopy(observation); changed[key]=True
    check('strict inventory observation integer '+key, lambda changed=changed:worker_ns['validate_inventory'](inventory,changed), True)
recipe=json.loads(source(OLD/'launch-recipe.json')); argv=recipe['runner_command_argv']; marker=argv.index('--')
runner_args=argv[7:marker]; declared=[]; outputs=[]
for i,arg in enumerate(runner_args):
    if arg=='--input': declared.append(runner_args[i+1])
    if arg=='--output': outputs.append(runner_args[i+1])
check('runner command exact unique finite input list',lambda:len(declared)==len(set(declared))==1524 and set(declared)==set(recipe['exact_input_sha256']),structural=True)
check('runner command exact unique four outputs',lambda:outputs==recipe['expected_output_paths'] and len(set(outputs))==4,structural=True)
check('runner child argv exact',lambda:argv[marker+1:]==recipe['worker_command_argv'],structural=True)
loader=source(OLD/'exact-source-dispatch-guard.py.txt').decode()
check('same-buffer loaders identical at two dispatch boundaries',lambda:argv[4]==recipe['worker_command_argv'][4]==loader,structural=True)
template=json.loads(source(NEW/'outer-command-template.json'))
check('outer exact loader and nullable final activation hash',lambda:template['argv'][4]==loader and template['argv'][-1] is None and template['argv'][5]==str(NEW/'launcher.py') and template['argv'][6]==pins[str(NEW/'launcher.py')],structural=True)
for name in old_defs:
    if name!='main':check('outer conserved function '+name,lambda name=name:ast.dump(old_defs[name],include_attributes=False)==ast.dump(outer_defs[name],include_attributes=False),structural=True)

main=outer_defs['main']; oldmain=old_defs['main']
handler=next(n for n in main.body if isinstance(n,ast.Try))
check('V1 issue retained before handler',lambda:any(isinstance(n,ast.Assign) and ast.unparse(n)=='launcher_identity = process_identity(os.getpid(), h)' for n in oldmain.body),structural=True)
check('V2 identity acquisition first protected instruction',lambda:ast.unparse(handler.body[0])=='launcher_identity = process_identity(os.getpid(), h)',structural=True)
prefix=namespaces['test-boundary-pure.py']['ns']['fixture']
for error in (PermissionError('fixture'),FileNotFoundError('fixture'),KeyboardInterrupt('fixture'),SystemExit('fixture')):
    def refuse(pid,h,error=error): raise error
    ident,record=prefix(refuse)
    check('identity error retained '+type(error).__name__,lambda ident=ident,record=record,error=error:ident is None and record=={'type':type(error).__name__,'message':str(error)},structural=True)

# Execute only the final outcome assembly with entirely fictional globals/callbacks.
start=next(i for i,n in enumerate(main.body) if isinstance(n,ast.Assign) and ast.unparse(n).startswith("raw = transcript.read_bytes() if transcript.exists()"))
fn=ast.FunctionDef(name='fictional_outcome',args=ast.arguments(posonlyargs=[],args=[],kwonlyargs=[],kw_defaults=[],defaults=[]),body=copy.deepcopy(main.body[start:]),decorator_list=[])
module=ast.fix_missing_locations(ast.Module(body=[fn],type_ignores=[]))
raw=b'fictional complete combined transcript\x00\xff\n'
for label,launcher_identity,runner_identity,runner,code,error,receipts in [
 ('identity refusal',None,None,None,None,{'type':'PermissionError','message':'fixture'},[]),
 ('pre-command refusal',{'pid':80001},None,None,None,{'type':'ValueError','message':'fixture'},[]),
 ('positive command',{'pid':80001},{'pid':80002},types.SimpleNamespace(pid=80002),0,None,[{'path':'/fictional/receipt','sha256':'a'*64}]),
 ('runner identity refusal',{'pid':80001},None,types.SimpleNamespace(pid=80002),1,{'type':'ValueError','message':'fixture'},[]),
]:
    saved={}; printed=[]
    ns={'os':types.SimpleNamespace(getpid=lambda:80001),'utc':lambda:'2030-01-01T00:00:00+00:00',
        'hashlib':hashlib,'base64':base64,'launcher_identity':launcher_identity,'runner_identity':runner_identity,
        'runner':runner,'runner_code':code,'error':error,'receipt_refs':receipts,
        'transcript':types.SimpleNamespace(exists=lambda:runner is not None,read_bytes=lambda:raw),
        'started':'2030-01-01T00:00:00+00:00','source_ref':{'path':'/fictional/source','sha256':'b'*64},
        'review_ref':{'path':'/fictional/review','sha256':'c'*64},'RECIPE':'/fictional/recipe','RECIPE_SHA':'d'*64,
        'reference':lambda p,h:{'path':str(p),'sha256':h},'save':lambda p,v:saved.update({p:copy.deepcopy(v)}),
        'canonical':lambda v:json.dumps(v,sort_keys=True,separators=(',',':'),allow_nan=False),
        'print':lambda v,flush:printed.append(v)}
    exec(compile(module,'fictional-outcome-only','exec'),ns);result=ns['fictional_outcome']();v=saved['outer-outcome.json']
    check(label+' persisted/printed exact envelope',lambda:len(printed)==1 and json.loads(printed[0])==v and result==v['outer_exit_code'],structural=True)
    check(label+' complete transcript',lambda:base64.b64decode(v['runner_combined_output']['data'])==(raw if runner is not None else b'') and v['runner_combined_output']['byte_count']==len(raw if runner is not None else b''),structural=True)
    check(label+' honest identity and terminal flags',lambda:('launcher_identity'in v)==(launcher_identity is not None) and ('runner_identity'in v)==(runner_identity is not None) and v['direct_tool_terminal_collected'] is False and v['compiler_launch_authorized'] is False and v['proof_acceptance'] is False and v['full_port_complete'] is False,structural=True)
    check(label+' complete known controls',lambda:v['control_pids']==([80001,80002] if runner else [80001]),structural=True)
    check(label+' no fabricated positive receipt',lambda:v['all_command_receipts_listed']==bool(receipts) and v['unrecorded_child_group_identity']==(runner is not None and not bool(receipts)) and (result==0)==bool(receipts),structural=True)

for path in pins:source(path)
result={'schema':'hol_remaining100_success_preservation_independent_source_checks_v2','counts':counts,
    'total':sum(counts.values()),'cases':cases,'reproduced_author_cases':130,'checked_source_files':51,
    'all_source_pins_reread_unchanged':True,'actual_original_artifact_reads':False,
    'actual_main_archive_scan_resource_lock_runner_calls':False,'proof_acceptance':False,'full_port_complete':False}
save('independent-results.json',result)
print(json.dumps({'reproduced_author_cases':130,'independent_counts':counts,'total':result['total'],
    'all_source_pins_unchanged':True,'actual_operational_calls':False},sort_keys=True))
