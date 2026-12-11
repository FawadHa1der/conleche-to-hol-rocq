"""Owned fictional validators and AST conservation; no operational imports or scans."""
import ast,copy,datetime,hashlib,json,re,types
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-final-absence-source-v6'
cases=[]
def check(name,value):assert value,name;cases.append({'name':name,'passed':True})
def selected(path,names,ns):
    tree=ast.parse(path.read_bytes());nodes=[n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name in names]
    assert {n.name for n in nodes}==set(names)
    exec(compile(ast.Module(body=nodes,type_ignores=[]),str(path),'exec'),ns);return ns
def rejected(name,call):
    try:call()
    except (ValueError,AssertionError,KeyError,TypeError):check(name,True)
    else:raise AssertionError(name+' accepted')
builder=selected(H/'build-source.py',['digest','key','assignment','rewrite'],{'ast':ast})
bt=ast.parse((H/'build-source.py').read_bytes())
for n in bt.body:
    if isinstance(n,ast.Assign)and any(isinstance(x,ast.Name)and x.id in ['CHANGES','LITERALS']for x in n.targets):exec(compile(ast.Module(body=[n],type_ignores=[]),'pure-literals','exec'),builder)
old=(E/'persistent-string-promotion-final-absence-source-v5/collector.py').read_bytes();new=(H/'collector.py').read_bytes()
generated,cons=builder['rewrite'](old);check('exact six global and three literal source regeneration',generated==new)
check('nine other definitions conserved byte for byte',len(cons['unchanged_definitions'])==9)
v10=E/'persistent-string-promotion-recovery-gate-source-v10/recovery_operational_v10.py';v11=E/'persistent-string-promotion-recovery-gate-source-v11/recovery_operational_v11.py'
check('pinned V10 utility source',hashlib.sha256(v10.read_bytes()).hexdigest()=='424a4e0f78b1c93a16caa74087af226ab4819a2df175763dfd1c9c3ff2ff3685')
check('pinned V11 utility source',hashlib.sha256(v11.read_bytes()).hexdigest()=='df8bb6ce5aeab71a49c9ce675f7655a7e1bf6d791cb016cecddc7298585d56b1')
utilities=['need','exact','same','utc','ref','flags','validate_absence'];fa={n.name:n for n in ast.parse(v10.read_bytes()).body if isinstance(n,ast.FunctionDef)};fb={n.name:n for n in ast.parse(v11.read_bytes()).body if isinstance(n,ast.FunctionDef)}
for name in utilities:check('V10/V11 selected utility AST identical '+name,ast.dump(fa[name],include_attributes=False)==ast.dump(fb[name],include_attributes=False))
recovery=selected(v10,utilities,{'datetime':datetime,'Path':Path,'re':re})
legacy_path=E/'launch-persistent-string-promotion-actual-v6.py'
legacy=selected(legacy_path,['require','integer','validate_leader','leader_union','exact_leaders'],{'same_json':recovery['same']})
ns={'Path':Path,'json':json,'hashlib':hashlib,'C':C,'E':E}
tree=ast.parse(new)
for n in tree.body:
    if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in ['SELF','OUT','ACTIVATION','ROOT_REVIEW','PREPARED','HISTORY','OUTER','OUTER_SHA','RECOVERY','RECOVERY_SHA','LEGACY','LEGACY_SHA','SOURCE_PINS','ABSENCE_SCHEMA','PREPARATION_FIELDS','ACTIVATION_FIELDS']:
        exec(compile(ast.Module(body=[n],type_ignores=[]),'source-literals','exec'),ns)
selected(H/'collector.py',['need','reference','validate_prepared','validate_activation'],ns)
now=datetime.datetime(2030,1,1,1,0,2,tzinfo=datetime.timezone.utc)
history={'schema':'owned-fictional-eleven-job-history','jobs':[{'session_id':s}for s in [None,20696,35992,42707,46293,46479,64642,70628,72360,73700,87689]],'recorded_utc':'2030-01-01T00:59:00+00:00','proof_acceptance':False,'full_port_complete':False}
raw=(json.dumps(history,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();sha=hashlib.sha256(raw).hexdigest()
prepared={'schema':'persistent_string_promotion_v8_boundary_preparation_v1','history':history,'history_ref':{'path':str(ns['HISTORY']),'sha256':sha},'complete_input_refs':{str(ns['HISTORY']):sha},'leaders':[{'pid':10000+i,'pgrp':10000+i,'ppid':20000+i%59,'rss_bytes':0,'start_ticks':100+i,'state':'S'}for i in range(585)],'required_absent_pids':list(range(20000,20059)),'latest_history_utc':'2030-01-01T00:59:00+00:00','post_disposition_sessions':[20696,35992,42707,46293,46479,64642,70628,72360,73700,87689],'archive_representation':{'fictional':True},'physical_identity_or_current_absence_observed':False,'gate_issued':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
result=ns['validate_prepared'](prepared,{},recovery,legacy)
check('fictional585 leaders59 controls ten positive sessions accepted',result==(prepared['leaders'],prepared['required_absent_pids']))
check('genuine null job remains only in complete fictional history',history['jobs'][0]['session_id']is None and None not in prepared['post_disposition_sessions'])
mutations=[('old four sessions',lambda p:p.__setitem__('post_disposition_sessions',[35992,46479,72360,87689])),('null invented as positive session',lambda p:p['post_disposition_sessions'].insert(0,None)),('positive session order',lambda p:p['post_disposition_sessions'].reverse()),('session type bool',lambda p:p['post_disposition_sessions'].__setitem__(0,True)),('leader omitted',lambda p:p['leaders'].pop()),('old 351 leaders',lambda p:p.__setitem__('leaders',p['leaders'][:351])),('duplicate leader',lambda p:p['leaders'].__setitem__(0,p['leaders'][1])),('leader identity mismatch',lambda p:p['leaders'][0].__setitem__('pgrp',9999)),('control omitted',lambda p:p['required_absent_pids'].pop()),('old 33 controls',lambda p:p.__setitem__('required_absent_pids',p['required_absent_pids'][:33])),('duplicate control',lambda p:p['required_absent_pids'].__setitem__(0,p['required_absent_pids'][1])),('control bool',lambda p:p['required_absent_pids'].__setitem__(0,True)),('history changed',lambda p:p['history'].__setitem__('extra',True)),('history old path',lambda p:p['history_ref'].__setitem__('path',str(E/'persistent-string-promotion-boundary-bindings-v5/post-disposition-history.json'))),('history finite pin omitted',lambda p:p['complete_input_refs'].clear()),('extra preparation field',lambda p:p.__setitem__('extra',False))]
for flag in ['physical_identity_or_current_absence_observed','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete']:mutations.append(('authority '+flag,lambda p,flag=flag:p.__setitem__(flag,True)))
for name,mutate in mutations:
    p=copy.deepcopy(prepared);mutate(p);rejected(name,lambda p=p:ns['validate_prepared'](p,{},recovery,legacy))
source_sha=hashlib.sha256(new).hexdigest();prepared_sha=hashlib.sha256(json.dumps(prepared).encode()).hexdigest()
review={'source_review_passed':True,'blocking_findings':[],'checked_files':{str(ns['SELF']):source_sha,**ns['SOURCE_PINS']},'proof_acceptance':False,'full_port_complete':False};review_raw=json.dumps(review).encode();review_sha=hashlib.sha256(review_raw).hexdigest()
activation={'schema':'persistent_string_promotion_final_absence_root_disposition_v1','issuer':'root','issued_utc':now.isoformat(),'source':ns['reference'](ns['SELF'],source_sha),'root_source_review':ns['reference'](ns['ROOT_REVIEW'],review_sha),'prepared_result':ns['reference'](ns['PREPARED'],prepared_sha),'actual_preparation_accepted':True,'no_intervening_command_jobs':True,'proof_acceptance':False,'full_port_complete':False}
def reader(p,d):assert str(p)==str(ns['ROOT_REVIEW'])and d==review_sha;return review_raw
check('pure in-memory closed activation accepted',ns['validate_activation'](activation,source_sha,reader,json.loads,recovery,now)==activation['prepared_result'])
for name,mutate in [('unaccepted preparation',lambda a:a.__setitem__('actual_preparation_accepted',False)),('intervening jobs',lambda a:a.__setitem__('no_intervening_command_jobs',False)),('stale activation',lambda a:a.__setitem__('issued_utc','2030-01-01T00:58:01+00:00')),('future activation',lambda a:a.__setitem__('issued_utc','2030-01-01T01:00:03+00:00')),('extra activation',lambda a:a.__setitem__('extra',False)),('proof claim',lambda a:a.__setitem__('proof_acceptance',True)),('old prepared path',lambda a:a['prepared_result'].__setitem__('path',str(E/'persistent-string-promotion-boundary-bindings-v5/preparation-result.json'))),('bad source',lambda a:a['source'].__setitem__('sha256','f'*64))]:
    a=copy.deepcopy(activation);mutate(a);rejected(name,lambda a=a:ns['validate_activation'](a,source_sha,reader,json.loads,recovery,now))
template=json.loads((H/'command-template.json').read_bytes());oldtemplate=json.loads((E/'persistent-string-promotion-final-absence-source-v5/command-template.json').read_bytes());argv=template['argv']
check('only final ninth argument pending',len(argv)==9 and [i for i,v in enumerate(argv)if v is None]==[8])
check('source path and duplicate exact digests',argv[5:8]==[str(H/'collector.py'),source_sha,source_sha])
check('unchanged interpreter switches and byte-identical loader',argv[:5]==oldtemplate['argv'][:5])
rewrite=[n for n in ast.parse(argv[4]).body if isinstance(n,ast.Assign)and any(isinstance(x,ast.Attribute)and isinstance(x.value,ast.Name)and x.value.id=='sys'and x.attr=='argv'for x in n.targets)]
check('single loader argv rewrite',len(rewrite)==1)
fake=types.SimpleNamespace(argv=['-c',*argv[5:8],'a'*64]);exec(compile(ast.Module(body=rewrite,type_ignores=[]),'fictional-routing','exec'),{'sys':fake,'p':argv[5]})
check('source SHA and activation SHA route to main',fake.argv==[argv[5],source_sha,'a'*64])
check('template inert authority',all(template[k]is False for k in ['execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete']))
result={'schema':'persistent_string_promotion_final_absence_source_v6_fictional_checks_v1','checks':cases,'total':len(cases),'actual_operational_imports':False,'actual_scan_or_activation':False,'actual_payload_reads':False,'proof_acceptance':False,'full_port_complete':False}
with(H/'source-checks.json').open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({k:v for k,v in result.items()if k!='checks'},sort_keys=True))
