"""Pure source design review. No Lean, environment/provider, process or archive IO."""
from pathlib import Path
import ast
import copy
import hashlib
import json
import os
import stat
import sys

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT/'verification/cloud'
AUTHOR = C/'evidence/native-explicit-theorem-output-route-source-v2'
OUT = C/'evidence/native-explicit-theorem-output-route-independent-v3'
OUT.mkdir(exist_ok=False)
pins = {}
blocked = []


def guard(event, args):
    if event == 'open' and isinstance(args[0], (str, bytes, os.PathLike)):
        p = Path(os.fsdecode(args[0])).absolute()
        mode = args[1] or ''
        flags = args[2] if len(args) > 2 else 0
        write = any(x in mode for x in 'wax+') or flags & (os.O_WRONLY | os.O_RDWR | os.O_CREAT)
        allowed = p.is_relative_to(OUT) if write else p.is_relative_to(ROOT)
        if not allowed:
            blocked.append({'event': event, 'path': str(p)})
            raise RuntimeError('outside source review boundary')
    if event.startswith(('subprocess.', 'socket.')) or event in ('os.system', 'os.fork', 'os.posix_spawn'):
        blocked.append({'event': event})
        raise RuntimeError('no process/network action')


sys.addaudithook(guard)


def signature(s):
    return (s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns)


def read(path, sha=None, size=None):
    p = Path(path)
    if not p.is_absolute(): p = ROOT/p
    assert p.is_relative_to(ROOT) and p.resolve() == p
    before = p.lstat()
    assert stat.S_ISREG(before.st_mode)
    raw = p.read_bytes()
    assert signature(before) == signature(p.lstat())
    digest = hashlib.sha256(raw).hexdigest()
    assert sha is None or digest == sha, str(p)
    assert size is None or len(raw) == size, str(p)
    pins[str(p)] = {'sha256':digest, 'bytes':len(raw)}
    return raw


def doc(path, sha=None): return json.loads(read(path,sha))


def save(name, value):
    with (OUT/name).open('x') as f:
        json.dump(value,f,indent=2,sort_keys=True,allow_nan=False)
        f.write('\n')


candidate = doc(C/'native-explicit-theorem-output-route-source-v2.json',
                '00dc37328f8092bae636a99e7241c2c9cf08e9e63703e70be5673587825c55d2')
manifest = doc(AUTHOR/'manifest.json','7c38cc22821e529609671e9d9808678075ce1a05738c48ec9ece642960b5aee6')
inputs = doc(AUTHOR/'input-pins.json')
assert len(inputs['files']) == 36 and inputs['failed_E7_V2_used'] is False
for mapping in (manifest['files'],inputs['files']):
    for p,row in mapping.items(): read(p,row['sha256'],row['bytes'])
for name in ['source-freeze.json','tool-result-observations.json','collection-supplement-freeze.json']:
    read(AUTHOR/name)
anchors = doc(AUTHOR/'source-anchors.json')['anchors']
assert len(anchors) == 25 and len({a['path'] for a in anchors}) == 11 and candidate['source_owner_count'] == 12
for a in anchors:
    raw = read(a['path'],a['source_sha256'])
    excerpt = ''.join(raw.decode().splitlines(keepends=True)[a['start_line']-1:a['end_line']])
    assert excerpt == a['excerpt']
    assert hashlib.sha256(excerpt.encode()).hexdigest() == a['excerpt_sha256']

# The only executed author source is the exact AST of the three pure functions
# and the interface/fixture/model statements in main. IO/freezing statements
# are excluded; no author main or runtime code is dispatched.
source_path = C/'evidence/freeze-native-theorem-output-route-source-v2.py'
source = read(source_path,'286fca1d7d12947af80581bcfe112d35f198d74dcb9d0c9a639a0daba7372668').decode()
tree = ast.parse(source)
functions = [n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in
             ('digest','strict_literals','check_interface')]
assert len(functions) == 3
main = next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='main')
def assignment(node,name):
    return isinstance(node,ast.Assign) and any(isinstance(t,ast.Name) and t.id==name for t in node.targets)
begin = next(i for i,n in enumerate(main.body) if assignment(n,'interface'))
end = next(i for i,n in enumerate(main.body) if i>begin and assignment(n,'refs'))
nodes = functions + main.body[begin:end]
selected = ast.fix_missing_locations(ast.Module(body=nodes,type_ignores=[]))
ns = {'hashlib':hashlib,'copy':copy}
exec(compile(selected,str(source_path)+' [pure AST only]','exec'),ns)
assert ns['interface'] == doc(AUTHOR/'successor-interface.json')
expected = doc(AUTHOR/'finite-source-validation.json')
assert ns['results'] == expected['cases'] and ns['models'] == expected['nested_isolation_source_model_cases']
assert len(ns['results']) == 34 and len(ns['models']) == 8
save('author-pure-replay.json',{'source_sha256':hashlib.sha256(source.encode()).hexdigest(),
    'function_ASTs':[{'name':n.name,'sha256':hashlib.sha256(ast.dump(n,include_attributes=False).encode()).hexdigest()}
                    for n in functions],
    'statement_span':{'start_line':main.body[begin].lineno,'end_line':main.body[end-1].end_lineno},
    'cases':ns['results'],'models':ns['models'],'exact_author_output_reproduced':True,
    'Lean_or_collector_executed':False,'full_port_complete':False})

interface = ns['interface']
checks = []
def accepts(v):
    try: ns['check_interface'](v)
    except (AssertionError,KeyError,TypeError,UnicodeError): return False
    return True
def case(label,ok):
    assert ok,label
    checks.append({'case':label,'passed':True})
case('exact interface accepted',accepts(copy.deepcopy(interface)))
for key in interface:
    v=copy.deepcopy(interface);del v[key]
    case('missing top level refused: '+key,not accepts(v))
    # Scalar top-level members cannot receive a dict key; only nested maps.
    if isinstance(interface[key],dict):
        v=copy.deepcopy(interface);v[key]['unexpected']='x'
        case('extra nested key refused: '+key,not accepts(v))

def leaves(value,path=()):
    if type(value)is dict:
        for k,v in value.items():yield from leaves(v,path+(k,))
    elif type(value)is list:
        for k,v in enumerate(value):yield from leaves(v,path+(k,))
    else:yield path,value
def changed(path,replacement):
    v=copy.deepcopy(interface);at=v
    for key in path[:-1]:at=at[key]
    at[path[-1]]=replacement
    return v
boolean_paths=[p for p,v in leaves(interface)if type(v)is bool]
for path in boolean_paths:
    value=interface
    for key in path:value=value[key]
    case('numeric bool alias refused: '+'.'.join(path),not accepts(changed(path,int(value))))
for key in interface['actual_bindings']:
    case('invented actual binding refused: '+key,not accepts(changed(('actual_bindings',key),False)))
for path,replacement,label in [
    (('invocation','additional_cli_argument'),'-Dweak.stderrAsMessages=false','weak option'),
    (('invocation','additional_cli_argument'),'-DLean.Core.stderrAsMessages=false','accessor used as CLI name'),
    (('invocation','additional_cli_argument'),'-DstderrAsMessages=false -DstderrAsMessages=true','duplicate option'),
    (('raw_records','header_and_footer_schema'),'native_explicit_theorem_audit_raw_v1','old raw schema'),
    (('run_contract','schema'),'native_explicit_theorem_run_contract_v1','old run contract'),
    (('collector_ack','fields'),interface['collector_ack']['fields'][::-1],'ACK field reversal'),
    (('collector_ack','fields'),interface['collector_ack']['fields']+['stderrBytes'],'ACK duplicate field'),
    (('collector_ack','stderr_fields_describe'),'filtered payload','stderr filtering'),
    (('collector_ack','stdout_fields_describe'),'copied stderr','stdout stream swap'),
    (('collector_ack','producerExit'),0,'numeric exit'),
    (('collection_policy','resource_bounds'),{'rss':False},'invented runtime resource binding'),
    (('run_contract','added_fields','expectedStdoutBytes'),'00','noncanonical empty byte count'),
    (('run_contract','added_fields','expectedStdoutSha256'),'f'*64,'wrong empty stdout hash'),
    (('run_contract','expected_audit_payload_hash_in_own_contract'),'f'*64,'self-bound payload hash')]:
    case('independent refusal: '+label,not accepts(changed(path,replacement)))

# Construct stream identities by actual conditional replacement composition in
# the source model, independently of the author's direct Boolean conjunction.
for top in (False,True):
    for inner in (False,True):
        streams={'stdout':'external-out','stderr':'external-err'}
        streams['stdout']='top-buffer'
        if top:streams['stderr']='top-buffer'
        streams['stdout']='inner-buffer'
        if inner:streams['stderr']='inner-buffer'
        for channel in ('stdout','stderr'):
            actual=streams[channel].startswith('external-')
            expected=next(r['source_model_reaches_inherited_stream']for r in ns['models']if
                r['top_isolateStderr']==top and r['nested_isolateStderr']==inner and r['channel']==channel)
            case(f'composed stream identity {top}/{inner}/{channel}',actual==expected)

extra_spans=[]
for path,start,end,purpose in [
    (C/'evidence/native-explicit-theorem-audit-source-v1/selected-nightly/Lean/Elab/Command.lean',148,155,'mkState stores supplied options'),
    (C/'evidence/native-explicit-theorem-audit-source-v1/selected-nightly/Lean/Elab/Command.lean',230,232,'getOptions reads scoped state'),
    (C/'evidence/native-explicit-theorem-audit-source-v1/selected-nightly/Lean/Elab/Command.lean',905,923,'top-level execution and option-scope caveat'),
    (C/'evidence/native-explicit-theorem-audit-source-v1/selected-nightly/Lean/Shell.lean',531,547,'setup load only when named; frontend options')]:
    raw=read(path);excerpt=''.join(raw.decode().splitlines(keepends=True)[start-1:end])
    extra_spans.append({'path':str(path),'sha256':hashlib.sha256(raw).hexdigest(),'start_line':start,
                        'end_line':end,'purpose':purpose,'excerpt':excerpt,
                        'excerpt_sha256':hashlib.sha256(excerpt.encode()).hexdigest()})
save('independent-results.json',{'schema':'native_output_route_independent_source_checks_v2',
    'cases':checks,'total':len(checks),'passed':len(checks),'Boolean_paths_checked':len(boolean_paths),
    'runtime_claim':False,'actual_Lean_or_collector_execution':False,'full_port_complete':False})
save('additional-source-spans.json',extra_spans)
for path,row in list(pins.items()):read(path,row['sha256'],row['bytes'])
assert not blocked
save('checked-inputs.json',{'schema':'native_output_route_independent_input_pins_v2','files':pins,
    'count':len(pins),'all_author36_inputs_rehashed':True,'all25_anchors_reconstructed':True,
    'prohibited_access_attempts':blocked,'runtime_acceptance':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'author_contract_cases':34,'author_isolation_models':8,'independent_cases':len(checks),
                  'checked_files':len(pins),'prohibited_accesses':0,'full_port_complete':False}),flush=True)
