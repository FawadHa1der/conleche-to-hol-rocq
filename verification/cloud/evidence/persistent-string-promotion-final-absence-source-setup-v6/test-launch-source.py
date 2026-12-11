"""Pure in-memory launch rendering and narrow source conservation checks."""
import ast,copy,hashlib,json,re
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-final-absence-source-setup-v6';OLD=E/'persistent-string-promotion-final-absence-root-launch-v5'
checks=[];checked={}
def check(name,condition):assert condition,name;checks.append(name)
def source(path,pin=None):
    raw=path.read_bytes();sha=hashlib.sha256(raw).hexdigest();assert pin is None or sha==pin;checked[str(path)]=sha;return raw
def reject(name,call):
    try:call()
    except (AssertionError,ValueError,TypeError,KeyError):check(name,True)
    else:raise AssertionError(name+' accepted')
builder=source(H/'build-launch-source.py');tree=ast.parse(builder)
names={'digest','validate_parameters','substitutions','render'}
nodes=[n for n in tree.body if isinstance(n,ast.Assign)or(isinstance(n,ast.FunctionDef)and n.name in names)]
ns={'Path':Path,'ast':ast,'hashlib':hashlib,'re':re}
exec(compile(ast.Module(body=nodes,type_ignores=[]),'<selected pure source renderer>','exec'),ns)
pending=json.loads(source(H/'parameters.pending.json'))
check('exact three unresolved actual digest slots',set(pending)==ns['PARAMETERS']and all(v is None for v in pending.values()))
reject('all null parameters refuse before render',lambda:ns['validate_parameters'](pending))
fictional={'root_source_review_sha256':'1'*64,'actual_capture_acceptance_sha256':'2'*64,'prepared_result_sha256':'3'*64}
check('fictional complete parameter shape accepted in memory',ns['validate_parameters'](fictional)==fictional)
for name in fictional:
    for value in [None,True,123,'f'*63,'F'*64,'/fictional/path']:
        v=dict(fictional);v[name]=value;reject('invalid '+name+' '+repr(value),lambda v=v:ns['validate_parameters'](v))
for name,value in [('extra slot',{**fictional,'extra':'4'*64}),('missing slot',{k:v for k,v in fictional.items()if k!='prepared_result_sha256'})]:reject(name,lambda value=value:ns['validate_parameters'](value))
pins={'collector.py':'ac781ea80976f633c626eb8e9371ef618e73bf634cb5a9cc926ad2221f6f8ae4','command-template.json':'f7fcaff45f34b2ca5c5e5a6e1800ed0d3002afaf4e82824c971177c297ca285e','root-disposition-template.json':'a8fc8fb175832e55ee1f2254ab0bf192c121d083156790e1297c5dde2928df3c'}
for name,pin in pins.items():source(E/'persistent-string-promotion-final-absence-source-v5'/name,pin);check('hard-bound current collector interface '+name,True)
for name,pin in ns['BASELINES'].items():
    old=source(OLD/name,pin);out,report=ns['render'](name,old,fictional);newtree=ast.parse(out)
    check(name+' inverse source conservation',report['inverse_substitution_byte_identical']is True)
    olddefs={n.name:ast.get_source_segment(old.decode(),n)for n in ast.parse(old).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
    newdefs={n.name:ast.get_source_segment(out.decode(),n)for n in newtree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
    check(name+' all helper definitions byte identical',olddefs==newdefs)
    compile(out,'<fictional generated source, never executed>','exec')
    reject(name+' changed predecessor refused',lambda name=name,old=old:ns['render'](name,old+b'\n',fictional))
    reject(name+' unresolved real parameters refused',lambda name=name,old=old:ns['render'](name,old,pending))
    for field in ['persistent-string-promotion-final-absence-source-v5','persistent-string-promotion-final-absence-root-launch-v6','persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json']:
        check(name+' fresh interface '+field,field in out.decode())
    check(name+' no old capture/prepared generation remains','persistent-string-promotion-boundary-bindings-v5'not in out.decode()and'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v5.json'not in out.decode())
    if name=='issue-request.py':
        check('issue fresh prepared-result path','persistent-string-promotion-boundary-bindings-v6'in out.decode())
        check('issue exact six positive sessions',"prepared['post_disposition_sessions']==[35992,46479,64642,72360,73700,87689]"in out.decode())
        check('issue preserves serial acceptance assertions',"template['actual_preparation_accepted']=True;template['no_intervening_command_jobs']=True"in out.decode())
        check('issue exact nine argument doubled digest route',"len(argv)==9 and argv[-1]is None and argv[6]==argv[7]==template['source']['sha256'] and argv[5]==template['source']['path']"in out.decode())
        check('issue fresh disposition and root review interface','persistent-string-promotion-final-absence-root-disposition-v6.json'in out.decode()and'persistent-string-promotion-final-absence-root-source-review-v5.json'in out.decode())
    else:
        check('confirm strict null-session synchronous route preserved',"assert collection['session_id']is None and collection['collections']==[]"in out.decode())
        check('confirm strict terminal validator pin unchanged','35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3'in out.decode())
        check('confirm exact source pin advanced',pins['collector.py']in out.decode())
        check('confirm fresh actual review interface','persistent-string-promotion-final-absence-root-actual-terminal-review-v3.json'in out.decode())
        for literal in ["ns['validate_collection'](adapted,argv,outcome)","col['validate_activation'](activation,checked[str(H/'collector.py')],read,h['strict_json'],recovery,recovery['utc'](outcome['started_utc']))","col['validate_prepared'](prepared,h,recovery,legacy)","assert all(ns['utc'](a)<=ns['utc'](b)for a,b in zip(times,times[1:]))"]:
            check('confirm unchanged strict check '+literal,literal in out.decode())
main=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='main')
validate_line=min(n.lineno for n in ast.walk(main)if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='validate_parameters')
mkdir_line=min(n.lineno for n in ast.walk(main)if isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute)and n.func.attr=='mkdir')
check('main validates all real pins before output directory creation',validate_line<mkdir_line)
check('no operational source function is selected for fixture execution',not any(isinstance(n,ast.FunctionDef)and n.name in ['main','save']for n in nodes))
check('source-only generator contains no exec eval or process calls',not any(isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id in ['exec','eval','system','run','Popen']for n in ast.walk(tree)))
checked[str(Path(__file__))]=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
value={'schema':'persistent_string_promotion_final_absence_launch_source_setup_v6_checks_v1','checks':checks,'total':len(checks),'checked_source_files':dict(sorted(checked.items())),'fixture_source_rendered_in_memory_only':True,'real_parameters_all_null':True,'actual_launch_source_written':False,'actual_activation_or_scan_performed':False,'actual_payload_or_process_reads':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
raw=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();(H/'source-checks.json').open('xb').write(raw)
print(json.dumps({k:v for k,v in value.items()if k not in ['checks','checked_source_files']},sort_keys=True))
