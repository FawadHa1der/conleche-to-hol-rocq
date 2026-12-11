"""Independent bounded source/conservation and fictional validator review only."""
import ast
import copy
import datetime
import hashlib
import json
import re
import stat
import types
from pathlib import Path

R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-final-absence-source-v5'
OLD=E/'persistent-string-promotion-final-absence-source-v4'
D=Path(__file__).parent
LIMIT=16*2**20
pins={};cases=[]
def sha(raw):return hashlib.sha256(raw).hexdigest()
def encode(value):return (json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def read(path,expected=None):
    before=path.lstat()
    assert stat.S_ISREG(before.st_mode) and before.st_nlink==1 and before.st_size<=LIMIT and path.resolve()==path
    raw=path.read_bytes();after=path.lstat()
    for key in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'):
        assert getattr(before,key)==getattr(after,key)
    digest=sha(raw)
    assert expected is None or digest==expected,(str(path),digest,expected)
    assert str(path) not in pins or pins[str(path)]==digest
    pins[str(path)]=digest
    return raw
def check(name,value):
    assert value,name
    cases.append({'name':name,'passed':True})
def reject(name,call):
    try:call()
    except (ValueError,TypeError,KeyError,AssertionError):check(name,True)
    else:raise AssertionError(name+' was accepted')
def selected(raw,path,names,scope):
    nodes=[n for n in ast.parse(raw).body if isinstance(n,ast.FunctionDef) and n.name in names]
    assert {n.name for n in nodes}==set(names)
    exec(compile(ast.Module(body=nodes,type_ignores=[]),str(path),'exec',dont_inherit=True,optimize=0),scope)
    return scope
def text_of(raw,node):return ast.get_source_segment(raw.decode(),node)

manifest=json.loads(read(H/'manifest.json','f5265789777eb578b4b896039a3760ae6353f9da45299657e41b390977bb1b67'))
freeze=json.loads(read(H/'freeze.json','d5160dfe76e30b4078e16f25ee9a532690ad690200c4c76a1783c522a27418b4'))
check('frozen manifest binding exact',freeze['manifest']=={'path':str(H/'manifest.json'),'sha256':pins[str(H/'manifest.json')]})
for path,digest in manifest['checked_files'].items():read(Path(path),digest)
check('all 26 declared source metadata pins checked within 16 MiB',len(manifest['checked_files'])==26)
old=read(OLD/'collector.py','cecf77a5c19514a657fbd269d818f19d56fd7393510bebd78595c3dc68541b20')
new=read(H/'collector.py','ac781ea80976f633c626eb8e9371ef618e73bf634cb5a9cc926ad2221f6f8ae4')
prior=json.loads(read(C/'persistent-string-promotion-final-absence-root-source-review-v4.json','a2cf62fd5dadaf73c48ac9b6a4c4cb46ad64558281b1760bfec17669304ae221'))
check('predecessor clear review binds old collector',prior['issuer']=='root' and prior['source_review_passed'] is True and prior['blocking_findings']==[] and prior['source']=={'path':str(OLD/'collector.py'),'sha256':sha(old)} and prior['proof_acceptance'] is False and prior['full_port_complete'] is False)

replacements={
 "SELF=E/'persistent-string-promotion-final-absence-source-v4/collector.py'":"SELF=E/'persistent-string-promotion-final-absence-source-v5/collector.py'",
 "OUT=E/'persistent-string-promotion-final-absence-v5'":"OUT=E/'persistent-string-promotion-final-absence-v6'",
 "ACTIVATION=C/'persistent-string-promotion-final-absence-root-disposition-v5.json'":"ACTIVATION=C/'persistent-string-promotion-final-absence-root-disposition-v6.json'",
 "ROOT_REVIEW=C/'persistent-string-promotion-final-absence-root-source-review-v4.json'":"ROOT_REVIEW=C/'persistent-string-promotion-final-absence-root-source-review-v5.json'",
 "PREPARED=E/'persistent-string-promotion-boundary-bindings-v5/preparation-result.json'":"PREPARED=E/'persistent-string-promotion-boundary-bindings-v6/preparation-result.json'",
 "HISTORY=E/'persistent-string-promotion-boundary-bindings-v5/post-disposition-history.json'":"HISTORY=E/'persistent-string-promotion-boundary-bindings-v6/post-disposition-history.json'",
 "value['post_disposition_sessions'],[35992,46479,72360,87689]":"value['post_disposition_sessions'],[35992,46479,64642,72360,73700,87689]",
 'len(leaders)==351':'len(leaders)==467',
 'len(pids)==33':'len(pids)==42',
}
projected=old.decode()
for before,after in replacements.items():
    check('single permitted replacement '+before,projected.count(before)==1)
    projected=projected.replace(before,after)
check('entire collector equals exact nine permitted substitutions',projected.encode()==new)
olddefs={n.name:n for n in ast.parse(old).body if isinstance(n,ast.FunctionDef)}
newdefs={n.name:n for n in ast.parse(new).body if isinstance(n,ast.FunctionDef)}
check('ten functions conserved by name',set(olddefs)==set(newdefs) and len(newdefs)==10)
for name in sorted(set(newdefs)-{'validate_prepared'}):
    check('unchanged function bytes '+name,text_of(old,olddefs[name])==text_of(new,newdefs[name]))

recpath=E/'persistent-string-promotion-recovery-gate-source-v10/recovery_operational_v10.py'
recraw=read(recpath,'424a4e0f78b1c93a16caa74087af226ab4819a2df175763dfd1c9c3ff2ff3685')
rec=selected(recraw,recpath,('need','exact','same','utc','ref','flags'),{'datetime':datetime,'Path':Path,'re':re})
legpath=E/'launch-persistent-string-promotion-actual-v6.py'
legacy=selected(read(legpath,'15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42'),legpath,('require','integer','validate_leader','leader_union','exact_leaders'),{'same_json':rec['same']})
ns={'Path':Path,'json':json,'hashlib':hashlib,'C':C,'E':E}
allowed={'SELF','OUT','ACTIVATION','ROOT_REVIEW','PREPARED','HISTORY','OUTER','OUTER_SHA','RECOVERY','RECOVERY_SHA','LEGACY','LEGACY_SHA','SOURCE_PINS','PREPARATION_FIELDS','ACTIVATION_FIELDS'}
for node in ast.parse(new).body:
    if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name) and node.targets[0].id in allowed:
        exec(compile(ast.Module(body=[node],type_ignores=[]),'reviewed-constant-paths','exec'),ns)
selected(new,H/'collector.py',('need','reference','validate_prepared','validate_activation'),ns)
check('source pin map fully authenticated',all(pins[p]==d for p,d in ns['SOURCE_PINS'].items()))

# Every object below is fictional in-memory data; no production output is opened.
history={'schema':'fictional-seven-job-history','jobs':[{'session_id':s} for s in [35992,46479,None,72360,87689,73700,64642]],'proof_acceptance':False,'full_port_complete':False}
history_sha=sha(encode(history))
leaders=[{'pid':500000+i,'pgrp':500000+i,'ppid':700000+i%42,'rss_bytes':i,'start_ticks':1000+i,'state':'S'} for i in range(467)]
prepared={'schema':'persistent_string_promotion_v8_boundary_preparation_v1','history':history,'history_ref':{'path':str(ns['HISTORY']),'sha256':history_sha},'complete_input_refs':{str(ns['HISTORY']):history_sha},'leaders':leaders,'required_absent_pids':list(range(700000,700042)),'latest_history_utc':'2032-01-02T03:04:05+00:00','post_disposition_sessions':[35992,46479,64642,72360,73700,87689],'archive_representation':{'fictional':True},'physical_identity_or_current_absence_observed':False,'gate_issued':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
vp=lambda p:ns['validate_prepared'](p,{},rec,legacy)
check('valid fictional 467 42 six sessions',vp(prepared)==(leaders,prepared['required_absent_pids']))
check('null archive failure preserved in fictional seven jobs',prepared['history']['jobs'][2]['session_id'] is None and None not in prepared['post_disposition_sessions'])
mutations=[
 ('old 351 leaders',lambda p:p.__setitem__('leaders',p['leaders'][:351])),
 ('extra leader',lambda p:p['leaders'].append(p['leaders'][0])),
 ('duplicate leader identity',lambda p:p['leaders'].__setitem__(1,p['leaders'][0])),
 ('leader bool integer',lambda p:p['leaders'][0].__setitem__('start_ticks',True)),
 ('leader float integer',lambda p:p['leaders'][0].__setitem__('pid',500000.0)),
 ('leader extra field',lambda p:p['leaders'][0].__setitem__('extra',0)),
 ('leader invalid state',lambda p:p['leaders'][0].__setitem__('state','SS')),
 ('old 33 controls',lambda p:p.__setitem__('required_absent_pids',p['required_absent_pids'][:33])),
 ('control bool integer',lambda p:p['required_absent_pids'].__setitem__(0,True)),
 ('control float integer',lambda p:p['required_absent_pids'].__setitem__(0,700000.0)),
 ('unsorted control vector',lambda p:p['required_absent_pids'].reverse()),
 ('duplicate control',lambda p:p['required_absent_pids'].__setitem__(0,700001)),
 ('zero control',lambda p:p['required_absent_pids'].__setitem__(0,0)),
 ('null positive session',lambda p:p['post_disposition_sessions'].insert(0,None)),
 ('old positive sessions',lambda p:p.__setitem__('post_disposition_sessions',[35992,46479,72360,87689])),
 ('float positive session',lambda p:p['post_disposition_sessions'].__setitem__(0,35992.0)),
 ('reordered positive sessions',lambda p:p['post_disposition_sessions'].reverse()),
 ('old history path',lambda p:p['history_ref'].__setitem__('path',str(E/'persistent-string-promotion-boundary-bindings-v5/post-disposition-history.json'))),
 ('history bytes changed',lambda p:p['history']['jobs'].pop()),
 ('history pin omitted',lambda p:p['complete_input_refs'].clear()),
 ('malformed finite descriptor',lambda p:p['complete_input_refs'].__setitem__('/tmp/../fictional','a'*64)),
 ('non UTC latest history',lambda p:p.__setitem__('latest_history_utc','2032-01-02T03:04:05+01:00')),
 ('extra preparation field',lambda p:p.__setitem__('extra',None)),
 ('missing preparation field',lambda p:p.pop('archive_representation')),
]
for flag in ('physical_identity_or_current_absence_observed','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'):
    for value in (True,0,None):mutations.append(('strict false '+flag+' '+repr(value),lambda p,flag=flag,value=value:p.__setitem__(flag,value)))
for name,mutate in mutations:
    value=copy.deepcopy(prepared);mutate(value);reject(name,lambda value=value:vp(value))

now=datetime.datetime(2032,1,2,3,6,0,tzinfo=datetime.timezone.utc)
source_sha=sha(new)
review={'source_review_passed':True,'blocking_findings':[],'checked_files':{str(ns['SELF']):source_sha,**ns['SOURCE_PINS']},'proof_acceptance':False,'full_port_complete':False}
def activation_for(review,issued=None):
    raw=encode(review);digest=sha(raw)
    activation={'schema':'persistent_string_promotion_final_absence_root_disposition_v1','issuer':'root','issued_utc':issued or now.isoformat(),'source':ns['reference'](ns['SELF'],source_sha),'root_source_review':ns['reference'](ns['ROOT_REVIEW'],digest),'prepared_result':ns['reference'](ns['PREPARED'],sha(encode(prepared))),'actual_preparation_accepted':True,'no_intervening_command_jobs':True,'proof_acceptance':False,'full_port_complete':False}
    def reader(path,expected):
        assert path==ns['ROOT_REVIEW'] and expected==digest
        return raw
    return activation,reader
def va(value,reader):return ns['validate_activation'](value,source_sha,reader,json.loads,rec,now)
activation,reader=activation_for(review)
check('pure fictional root activation accepted',va(activation,reader)==activation['prepared_result'])
edge,edge_reader=activation_for(review,(now-datetime.timedelta(seconds=120)).isoformat())
check('exact 120 second freshness boundary accepted',va(edge,edge_reader)==edge['prepared_result'])
am=[('older than freshness limit',lambda a:a.__setitem__('issued_utc',(now-datetime.timedelta(seconds=120,microseconds=1)).isoformat())),('future activation',lambda a:a.__setitem__('issued_utc',(now+datetime.timedelta(microseconds=1)).isoformat())),('nonroot activation issuer',lambda a:a.__setitem__('issuer','peer')),('old source path',lambda a:a['source'].__setitem__('path',str(OLD/'collector.py'))),('incorrect source hash',lambda a:a['source'].__setitem__('sha256','f'*64)),('old prepared result path',lambda a:a['prepared_result'].__setitem__('path',str(E/'persistent-string-promotion-boundary-bindings-v5/preparation-result.json'))),('old root review path',lambda a:a['root_source_review'].__setitem__('path',str(C/'persistent-string-promotion-final-absence-root-source-review-v4.json'))),('extra activation field',lambda a:a.__setitem__('extra',True))]
for flag in ('actual_preparation_accepted','no_intervening_command_jobs'):
    for v in (False,1,None):am.append(('strict true '+flag+' '+repr(v),lambda a,flag=flag,v=v:a.__setitem__(flag,v)))
for flag in ('proof_acceptance','full_port_complete'):
    for v in (True,0,None):am.append(('activation strict false '+flag+' '+repr(v),lambda a,flag=flag,v=v:a.__setitem__(flag,v)))
for name,mutate in am:
    a=copy.deepcopy(activation);mutate(a);reject(name,lambda a=a:va(a,reader))
review_mutations=[('review not passed',lambda r:r.__setitem__('source_review_passed',False)),('review bool type',lambda r:r.__setitem__('source_review_passed',1)),('review blocking finding',lambda r:r['blocking_findings'].append('fictional')),('missing collector pin',lambda r:r['checked_files'].pop(str(ns['SELF']))),('missing dependency pin',lambda r:r['checked_files'].pop(next(iter(ns['SOURCE_PINS'])))),('review proof authority',lambda r:r.__setitem__('proof_acceptance',True))]
for name,mutate in review_mutations:
    r=copy.deepcopy(review);mutate(r);a,rd=activation_for(r);reject(name,lambda a=a,rd=rd:va(a,rd))

cmd=json.loads(read(H/'command-template.json'));oldcmd=json.loads(read(OLD/'command-template.json'))
expected=copy.deepcopy(oldcmd);expected['argv'][5:8]=[str(H/'collector.py'),source_sha,source_sha];expected['root_disposition_path']=str(ns['ACTIVATION'])
check('entire command template only exact new source and activation paths',cmd==expected)
check('exact nine arguments and final null only',len(cmd['argv'])==9 and [i for i,x in enumerate(cmd['argv']) if x is None]==[8])
assigns=[n for n in ast.parse(cmd['argv'][4]).body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Attribute) and isinstance(t.value,ast.Name) and t.value.id=='sys' and t.attr=='argv' for t in n.targets)]
check('single unchanged loader argv rewrite',len(assigns)==1)
fake=types.SimpleNamespace(argv=['-c',*cmd['argv'][5:8],'e'*64])
exec(compile(ast.Module(body=assigns,type_ignores=[]),'fictional-argv-rewrite','exec'),{'sys':fake,'p':str(H/'collector.py')})
check('loader preserves source SHA to main plus activation SHA',fake.argv==[str(H/'collector.py'),source_sha,'e'*64])
check('command and frozen author contract remain inert',all(cmd[k] is False for k in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete')) and freeze['actual_scan_or_activation'] is False)
read(Path(__file__))
report={'schema':'persistent_string_promotion_final_absence_independent_source_checks_v5','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'reviewer':'gen5_history_resume','source':{'path':str(H/'collector.py'),'sha256':source_sha},'checked_files':pins,'cases':cases,'total':len(cases),'changed_assignments':['SELF','OUT','ACTIVATION','ROOT_REVIEW','PREPARED','HISTORY'],'changed_function':'validate_prepared','other_nine_functions_byte_identical':True,'exact_three_literal_changes':True,'fixtures_are_fictional_in_memory':True,'production_main_or_load_sources_invoked':False,'actual_process_scan_performed':False,'actual_prepare_executed':False,'actual_gate_issued':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False,'blocking_findings':[]}
raw=encode(report);assert len(raw)<=LIMIT
with (D/'source-checks.json').open('xb') as out:out.write(raw)
print(json.dumps({'report':{'path':str(D/'source-checks.json'),'sha256':sha(raw)},'checks':len(cases),'checked_files':len(pins),'blocking_findings':[],'actual_process_scan_performed':False,'full_port_complete':False},sort_keys=True))
