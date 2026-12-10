"""Independent V2 driver delta/acceptance fixtures; source and fictional bytes only.

The complete real11 collection predicate is exercised over fictional dispatch
transcripts. The preparation acceptance component assumes the prior complete
preparation checks; no full actual boundary, prepare or runtime operation occurs.
"""
import ast
import copy
import hashlib
import json
from pathlib import Path
import shlex
import stat

E=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence')
PINNED={
 'driver':(E/'persistent-string-promotion-final-boundary-review-source-v2/review.py','af9593df5b1547000274bf5c8b481048f6bb320c33153d78691761b616ee3f1b'),
 'old':(E/'persistent-string-promotion-final-boundary-review-source-v1/review.py','fac18ee73d7711b84372115fd5edb3e1fd3822cddc28488990eaa5ddb680ec8e'),
 'preparation':(E/'persistent-string-promotion-boundary-preparation-source-v3/prepare.py','b12244a4741754dbd3a8951d2af63b61f8b56832c55fb5428c16041f1ebc5046'),
 'post':(E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py','35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3'),
 'contract':(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v2.json','e03211469f1867136416b8c34121bf646e30f855683bf9e50700a3939da5f37e'),
 'template':(E/'persistent-string-promotion-boundary-preparation-source-v3/command-template.json','800e4bd4fd323bfe2be03d92981bac261e23dc9c08bb39066bd6790cdea0573e'),
 'terminal_contract':(E/'persistent-string-promotion-boundary-preparation-source-v3/terminal-collection-contract.json','7ca8b1b0a4a246c52149ea3ef760fe4819d61bb0cfab296a69b3b76a717d1bb2')}
M={};raws={}
for name,(path,digest)in PINNED.items():
    raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==digest;raws[name]=raw
    if path.suffix=='.py':
        namespace={'__name__':'_independent_v2_protocol_'+name,'__file__':str(path)}
        exec(compile(raw,str(path),'exec'),namespace);M[name]=namespace
    else:M[name]=json.loads(raw)
D,O,P,T=M['driver'],M['old'],M['post'],M['preparation'];contract=M['contract']
checks=[]
def yes(name,fn):fn();checks.append({'name':name,'expected':'pass','passed':True})
def no(name,fn):
    try:fn()
    except(ValueError,TypeError,KeyError,RuntimeError)as error:
        checks.append({'name':name,'expected':'refuse','passed':True,'error':str(error)});return
    raise AssertionError('unexpected acceptance: '+name)
def check(v):assert v
def sha(b):return hashlib.sha256(b).hexdigest()
def when(n):return '2035-01-01T00:00:%02d+00:00'%n
def path(n):return str(E/'FICTIONAL_V2_ACCEPTANCE'/n)

def collection_fixture(session=777):
    outcome={'schema':'fictional_component_terminal','proof_acceptance':False,'full_port_complete':False}
    template=M['template'];argv=list(template['argv']);argv[-1]='a'*64
    request={'cmd':shlex.join(argv),'workdir':P['ROOT'],'yield_time_ms':1000,'max_output_tokens':10000}
    output=P['canon'](outcome)+'\n'
    base={'chunk_id':'fictional-start','wall_time_seconds':0.1,'original_token_count':5,'output':output if session is None else''}
    base['exit_code'if session is None else'session_id']=0 if session is None else session
    start={'tool':'exec_command','arguments':request,'tool_result':base};polls=[];last=start
    if session is not None:
        last={'tool':'write_stdin','arguments':{'session_id':session,'yield_time_ms':1000,'max_output_tokens':10000},
          'tool_result':{'chunk_id':'fictional-terminal','wall_time_seconds':0.1,'original_token_count':5,'output':output,'exit_code':0},'recorded_utc':when(9)}
        polls=[last]
    collection={'schema':M['terminal_contract']['collection_schema'],'recorded_utc':when(10),'session_id':session,
      'tool':last['tool'],'arguments':copy.deepcopy(last['arguments']),'tool_result':copy.deepcopy(last['tool_result']),
      'start':start,'collections':polls,'direct_tool_terminal_collected':True,'proof_acceptance':False,'full_port_complete':False}
    D['actual_collection'](collection,M['terminal_contract']['collection_schema'],template,'a'*64,outcome,P)
    return collection

def fixture(session=777,change=None):
    values={};pins={}
    def put(p,value):
        raw=D['encode'](value);values[p]=raw;pins[p]=sha(raw);return {'path':p,'sha256':pins[p]}
    history=put(contract['history_path'],{'fictional_history':True})
    complete={path('leaf-%d'%i):sha(b'fictional leaf')for i in range(T['EXPECTED_FILES'])}
    complete[history['path']]=history['sha256']
    original={'history_ref':history,'complete_input_refs':complete}
    preparation=put(contract['preparation_result_path'],original)
    collection=collection_fixture(session);terminal=put(contract['tool_terminal_collection_path'],collection)
    capsule={'original_preparation':preparation,'preparation_collection':terminal,'recorded_utc':when(30)}
    acceptance={key:None for key in contract['exact_fields']}
    acceptance.update(schema=contract['future_record_schema'],issuer='root',recorded_utc=when(20),
      checked_files=dict(pins),preparation_result=preparation,history=history,tool_terminal_collection=terminal,
      actual_tool_session=session,actual_tool_terminal_exit_code=0,input_count=T['EXPECTED_FILES'],
      input_bytes_per_pass=T['EXPECTED_BYTES'],complete_input_count_with_history=T['EXPECTED_FILES']+1)
    for key in contract['required_true_fields']:acceptance[key]=True
    for key in contract['required_false_fields']:acceptance[key]=False
    if change:change(acceptance,capsule,original,collection,pins,values)
    put(contract['future_record_path'],acceptance)
    retained=D['Retained'](pins,values,P['strict_json'])
    result=D['verify_preparation_acceptance'](capsule,original,collection,retained,M)
    return result

yes('source field set matches authoritative24-field contract',lambda:check(set(D['PREPARATION_ACCEPTANCE_FIELDS'].split())==set(contract['exact_fields'])and len(contract['exact_fields'])==24))
yes('future root acceptance path and source contract are pinned labels',lambda:check(str(D['ROOT_PREPARATION_ACCEPTANCE'])==contract['future_record_path']and D['SOURCES']['preparation_acceptance_contract']==PINNED['contract']))
yes('positive collected session acceptance',lambda:check(fixture()['actual_tool_session']==777))
yes('synchronous actual11 collection permits null session',lambda:check(fixture(None)['actual_tool_session']is None))
yes('old root acceptance source flags remain false in contract',lambda:check(contract['actual_record_issued']is False and contract['actual_preparation_accepted_by_this_contract']is False))
for key in contract['exact_fields']:
    no('closed acceptance requires '+key,lambda key=key:fixture(change=lambda a,*rest:a.pop(key)))
no('closed acceptance refuses extra field',lambda:fixture(change=lambda a,*rest:a.update(extra=True)))
for key in contract['required_true_fields']:
    for value in(False,1,None):no('literal true '+key+' '+repr(value),lambda key=key,value=value:fixture(change=lambda a,*rest:a.update({key:value})))
for key in contract['required_false_fields']:
    for value in(True,0,None):no('literal false '+key+' '+repr(value),lambda key=key,value=value:fixture(change=lambda a,*rest:a.update({key:value})))
for value in(False,0.0,1,-1,None):no('primitive accepted zero '+repr(value),lambda value=value:fixture(change=lambda a,*rest:a.update(actual_tool_terminal_exit_code=value)))
for value in(True,0,-1,777.0,'777',None,778):no('exact collected session '+repr(value),lambda value=value:fixture(change=lambda a,*rest:a.update(actual_tool_session=value)))
no('synchronous collection cannot acquire a session',lambda:fixture(None,lambda a,*rest:a.update(actual_tool_session=777)))
for key,expected in [('input_count',T['EXPECTED_FILES']),('input_bytes_per_pass',T['EXPECTED_BYTES']),('complete_input_count_with_history',T['EXPECTED_FILES']+1)]:
    for value in(False,expected-1,expected+1,float(expected)):
        no('exact primitive census '+key+' '+repr(value),lambda key=key,value=value:fixture(change=lambda a,*rest:a.update({key:value})))
for name,change in[
 ('missing original generated-history count',lambda a,c,o,*rest:o['complete_input_refs'].pop(next(iter(o['complete_input_refs'])))),
 ('extra original generated-history count',lambda a,c,o,*rest:o['complete_input_refs'].update({path('extra'):'b'*64})),
 ('unknown checked file',lambda a,*rest:a['checked_files'].update({path('unknown'):'b'*64})),
 ('nonmap checked files',lambda a,*rest:a.update(checked_files=[])),
 ('wrong root issuer',lambda a,*rest:a.update(issuer='peer')),
 ('wrong root schema',lambda a,*rest:a.update(schema='v1')),
 ('acceptance predates collection',lambda a,*rest:a.update(recorded_utc=when(8))),
 ('acceptance follows capsule',lambda a,*rest:a.update(recorded_utc=when(31))),
 ('acceptance not UTC',lambda a,*rest:a.update(recorded_utc='2035-01-01T00:00:20+01:00')),
 ('acceptance naive timestamp',lambda a,*rest:a.update(recorded_utc='2035-01-01T00:00:20')),
]:no(name,lambda change=change:fixture(change=change))
for key in contract['descriptor_fields']:
    no('acceptance missing checked anchor '+key,lambda key=key:fixture(change=lambda a,*rest:a['checked_files'].pop(a[key]['path'])))
    no('acceptance changed descriptor '+key,lambda key=key:fixture(change=lambda a,*rest:a.update({key:{'path':path('wrong'),'sha256':'b'*64}})))
    no('acceptance descriptor extra field '+key,lambda key=key:fixture(change=lambda a,*rest:a.update({key:{**a[key],'extra':True}})))

def observation_fixture(change=None,old=False):
    p=path('physical-input');data=b'x';digest=sha(data)
    identity=dict(mode=stat.S_IFREG|0o644,uid=0,gid=0,dev=1,ino=1,nlink=1,size=1,mtime_ns=1,ctime_ns=1)
    ancestors={str(parent):dict(mode=stat.S_IFDIR|0o755,dev=1,ino=1,nlink=2)for parent in Path(p).parents}
    row=dict(path=p,expected_sha256=digest,bytes_observed=1,observed_sha256=digest,completed=True,identity=identity,ancestors=ancestors,error=None)
    inventory=dict(path=p,expected_sha256=digest,identity=copy.deepcopy(identity),ancestors=copy.deepcopy(ancestors))
    if change:change(inventory)
    (O if old else D)['observation'](row,p,digest,{p:data},T,inventory)
yes('ordinary exact root inventory still accepted',observation_fixture)
yes('historical V1 bool-int inventory witness reproduced',lambda:observation_fixture(lambda v:v['identity'].update(nlink=True),old=True))
no('V2 rejects same bool-int inventory witness',lambda:observation_fixture(lambda v:v['identity'].update(nlink=True)))
no('V2 rejects float-int inventory ambiguity',lambda:observation_fixture(lambda v:v['identity'].update(uid=0.0)))
no('V2 rejects nested ancestor bool-int ambiguity',lambda:observation_fixture(lambda v:next(iter(v['ancestors'].values())).update(ino=True)))

old_tree,new_tree=ast.parse(raws['old']),ast.parse(raws['driver'])
def dump(n):return ast.dump(n,include_attributes=False)
def defs(t):return {n.name:n for n in t.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
od,nd=defs(old_tree),defs(new_tree)
changed={k for k in od if dump(od[k])!=dump(nd[k])}
yes('only expected four existing definitions change',lambda:check(changed=={'capsule_pins','observation','verify_preparation','verify_scan'}and len(od)-len(changed)==17))
yes('only acceptance predicate is added',lambda:check(nd.keys()-od.keys()=={'verify_preparation_acceptance'}and not od.keys()-nd.keys()))
yes('main full-prepare replay and exact19 report are unchanged',lambda:check(all(dump(od[k])==dump(nd[k])for k in('main','replay_preparation','actual_collection','boundary_record'))))
old_assign={n.targets[0].id:n for n in old_tree.body if isinstance(n,ast.Assign)}
new_assign={n.targets[0].id:n for n in new_tree.body if isinstance(n,ast.Assign)}
changed_assign={k for k in old_assign if dump(old_assign[k])!=dump(new_assign[k])}
yes('exact declared assignment substitutions only',lambda:check(changed_assign=={'HERE','CAPSULE','ROOT_REVIEW','GATE','SOURCES','REQUIRED_CONTROL_PINS'}))
yes('only exact new acceptance path and field-set assignments',lambda:check(new_assign.keys()-old_assign.keys()=={'ROOT_PREPARATION_ACCEPTANCE','PREPARATION_ACCEPTANCE_FIELDS'}))
normal=copy.deepcopy(new_tree)
normal.body=[n for n in normal.body if not(isinstance(n,ast.FunctionDef)and n.name=='verify_preparation_acceptance')and not(isinstance(n,ast.Assign)and n.targets[0].id in('ROOT_PREPARATION_ACCEPTANCE','PREPARATION_ACCEPTANCE_FIELDS'))]
normal.body=[copy.deepcopy(od[n.name])if isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name in changed else copy.deepcopy(old_assign[n.targets[0].id])if isinstance(n,ast.Assign)and n.targets[0].id in changed_assign else n for n in normal.body]
yes('whole module otherwise equals held V1 AST',lambda:check(dump(normal)==dump(old_tree)))
verify_node=nd['verify_preparation_acceptance'];loops=[n for n in verify_node.body if isinstance(n,ast.For)]
yes('true4 and false8 sets equal authoritative contract',lambda:check(set(ast.literal_eval(loops[0].iter))==set(contract['required_true_fields'])and set(ast.literal_eval(loops[1].iter))==set(contract['required_false_fields'])))
yes('root acceptance verified only after prior complete preparation checks',lambda:check(isinstance(nd['verify_preparation'].body[-2],ast.Expr)and ast.unparse(nd['verify_preparation'].body[-2].value.func)=='verify_preparation_acceptance'))
yes('scan chronology begins with accepted root UTC',lambda:check("times = [acceptance['recorded_utc'], activation['issued_utc']"in ast.unparse(nd['verify_scan'])))
yes('capsule20 and report19 protocols unchanged',lambda:check(D['CAPSULE_FIELDS']==O['CAPSULE_FIELDS']and len(D['CAPSULE_FIELDS'].split())==20 and dump(nd['boundary_record'])==dump(od['boundary_record'])))
print(json.dumps({'schema':'persistent_string_promotion_final_boundary_driver_v2_independent_acceptance_checks_v1',
 'all_passed':True,'check_count':len(checks),'checks':checks,'source_pins':{str(p):h for p,h in PINNED.values()},
 'source_only':True,'actual_root_acceptance_or_preparation_read':False,'actual_process_resource_scan_or_gate_operation':False,
 'fictional_complete_collection_predicate_used':True,'full_production_preparation_or_boundary_claimed':False,
 'independent_capture_helper_review_claimed':False,'execution_authorization':False,'compiler_launch_authorized':False,
 'proof_acceptance':False,'full_port_complete':False},indent=2,sort_keys=True))
