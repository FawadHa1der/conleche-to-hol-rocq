#!/usr/bin/env python3
"""Finite source/metadata authentication and selected in-memory predicates only."""
import ast, copy, datetime, hashlib, json, pathlib, re, stat
from pathlib import Path, PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq'); C=R/'verification/cloud'; E=C/'evidence'
H=E/'persistent-string-promotion-final-boundary-review-source-v4'; T=H/'retry-v2'
O=E/'persistent-string-promotion-final-boundary-review-independent-source-v4'
OLD=E/'persistent-string-promotion-final-boundary-review-source-v3'
SHA='60f531b28c5cc289828336c6e6ddda33f8d013b20803733918b4468a17779209'
CHECKED={}; SIZES={}; CHECKS=[]
def check(v,label):
 if not v:raise AssertionError(label)
 CHECKS.append(label)
def identity(s):return tuple(getattr(s,'st_'+k)for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns'))
def raw(p,digest=None):
 p=Path(p);check(p.is_relative_to(C)and p.resolve(strict=True)==p,'bounded canonical source metadata '+str(p))
 a=p.lstat();check(stat.S_ISREG(a.st_mode)and a.st_nlink==1 and a.st_size<=16*1024**2,'bounded regular metadata '+p.name)
 b=p.read_bytes();check(identity(a)==identity(p.lstat()),'unchanged metadata '+str(p))
 h=hashlib.sha256(b).hexdigest()
 if digest is not None:check(h==digest,'exact metadata hash '+str(p))
 CHECKED[str(p)]=h; SIZES[str(p)]=len(b);return b
def obj(p,digest=None):return json.loads(raw(p,digest))
def reject(f,label):
 try:f()
 except (ValueError,KeyError,TypeError):CHECKS.append('rejected '+label)
 else:raise AssertionError('accepted '+label)
def selected(s,functions,assignments=(),env=None):
 g={}if env is None else dict(env); nodes=[]
 for n in ast.parse(s).body:
  if isinstance(n,ast.FunctionDef)and n.name in functions:nodes.append(n)
  elif isinstance(n,ast.Assign)and any(isinstance(x,ast.Name)and x.id in assignments for x in n.targets):nodes.append(n)
 exec(compile(ast.Module(nodes,type_ignores=[]),'<independently-selected-pure-source>','exec'),g)
 return g
manifest=obj(H/'manifest.json','b2b9e5a860d5559d84cd6c06f717fbfd15165d3e4e0940fffc92574a284d0375')
check(manifest['file_count']==len(manifest['checked_files'])==80,'exact eighty author manifest members')
for p,h in manifest['checked_files'].items():
 raw(p,h);check(SIZES[p]==manifest['file_sizes'][p],'manifest byte size '+p)
check(sum(manifest['file_sizes'].values())==manifest['total_bytes']==2619741,'manifest exact total bytes')
freeze=obj(H/'freeze.json','2619bd5885732e460701560f695ea9ca7ac2cee5136315b0daec6ca0b418a349')
fr=obj(T/'freeze-tool-return.json');check(fr['tool']=='exec_command'and fr['tool_result']['exit_code']==0 and fr['tool_result']['chunk_id']=='ab8796','author exact successful freeze return')
check(json.loads(fr['tool_result']['output'])['freeze']['sha256']==CHECKED[str(H/'freeze.json')],'freeze return joins frozen bytes')
source=raw(H/'review.py',SHA).decode();baseline=raw(OLD/'review.py','119cc32ffd653b94b94ee329caedcff01f34f5e2eedff4514a690d9e45a84177').decode()
def defs(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
check(len(defs(source))==22 and defs(source)==defs(baseline),'all twenty-two definitions byte identical')
def assignments(s):return {tuple(x.id for x in n.targets if isinstance(x,ast.Name)):ast.dump(n,include_attributes=False)for n in ast.parse(s).body if isinstance(n,ast.Assign)}
a,b=assignments(baseline),assignments(source);changed={k[0]for k in a if a[k]!=b[k]}
expected={'CAPSULE','GATE','HERE','OUT','REQUIRED_CONTROL_PINS','ROOT_PREPARATION_ACCEPTANCE','ROOT_REVIEW','SOURCES'}
check(set(a)==set(b)and changed==expected,'exact eight changed globals')
def remainder(s):return [ast.dump(n,include_attributes=False)for n in ast.parse(s).body if not(isinstance(n,ast.Assign)and any(isinstance(x,ast.Name)and x.id in expected for x in n.targets))]
check(remainder(source)==remainder(baseline),'all remaining module AST identical')
names={x.id for n in ast.parse(source).body if isinstance(n,ast.Assign)for x in n.targets if isinstance(x,ast.Name)}
for n in ast.parse(source).body:
 if isinstance(n,ast.Assign):check(all(isinstance(q.func,ast.Name)and q.func.id in {'Path','str'}for q in ast.walk(n)if isinstance(q,ast.Call)),'source globals have only lexical Path/str constructors '+str(n.lineno))
g=selected(source,{'need','exact','ref','integer','capsule_pins','source_clearance','verify_preparation_acceptance'},names,{'Path':Path})
contract=obj(H/'CONTRACT.json');command=obj(H/'command-template.json');capsule=obj(H/'capsule-template.json');terminal=obj(H/'terminal-collection-contract.json')
check(contract['source']=={'path':str(H/'review.py'),'sha256':SHA},'contract exact source')
check(contract['fixed_source_dependencies']=={str(p):h for p,h in g['SOURCES'].values()},'contract exact eleven dependencies')
check([contract[k]for k in ('support_history_job_count','support_history_leader_count','support_history_control_count')]==[7,467,42],'support census seven jobs 467 leaders 42 controls')
check(all(contract[k]is None for k in ('actual_capsule_hash','actual_capture_acceptance_hash','actual_prepared_history_hash')),'all three actual anchors remain null')
check(all(contract[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete')),'source contract no runtime authority')
params=obj(T/'parameters.resolved.json');generation=obj(H/'source-generation.json')
check(generation['parameters']=={'path':str(T/'parameters.resolved.json'),'sha256':CHECKED[str(T/'parameters.resolved.json')]},'generation uses final retry parameter object')
check(generation['source_descriptors']==params['descriptors'],'generation exact parameter descriptors')
for name,d in params['descriptors'].items():check(CHECKED.get(d['path'])==d['sha256'],'parameter descriptor authenticated '+name)
for p,d in generation['files'].items():check(CHECKED.get(p)==d,'generated file hash bound '+p)
check(contract['original_binding']==params['descriptors']['binding'],'contract exact new selection')
check(all(contract['source_clearances'][k]==params['descriptors'][k]for k in contract['source_clearances']),'all five concrete source clearances match parameters')
oldcommand=obj(OLD/'command-template.json')
argv=command['argv'];check(len(argv)==9 and argv[:5]==oldcommand['argv'][:5],'closed nine argv with identical interpreter flags and loader')
check(argv[5:]==[str(H/'review.py'),SHA,SHA,None],'source loader and driver source SHA plus sole capsule null')
check('p,h=sys.argv[1:3];source=bound(p,h);sys.argv=[p,*sys.argv[3:]]'in argv[4],'loader exact driver argument handoff')
check('len(sys.argv)==3'in defs(source)['main'],'driver exact source SHA and capsule SHA count')
check(command['capsule_path']==str(g['CAPSULE'])and command['cwd']==str(R),'command exact cwd and capsule path')
check(all(command[k]is None for k in ('actual_command_request','actual_root_capsule','actual_tool_terminal_collection')),'all command actual references null')
check(len(capsule)==20 and set(capsule)==set(g['CAPSULE_FIELDS'].split()),'closed twenty capsule fields')
check(capsule['input_refs']=={}and capsule['recorded_utc']is None,'capsule future map and time unpopulated')
check(all(capsule[k]is False for k in ('actual_review_authorized','all_relevant_controls_listed','no_intervening_command_jobs','proof_acceptance','full_port_complete')),'inert capsule assertions')
anchors='source root_source_review original_binding original_preparation preparation_collection preparation_outcome scan_activation scan_collection scan_outcome scan_raw final_absence'.split()
check(sum(capsule[k]['sha256']is None for k in anchors)==9,'exact nine future capsule descriptor nulls')
check(terminal['poll_fields']==['tool','arguments','tool_result','recorded_utc'],'driver polls require local UTC timestamps')
check(type(terminal['terminal_exit_code_required'])is int and terminal['terminal_exit_code_required']==0,'terminal primitive exit zero')
check(terminal['root_must_accept_actual_terminal_before_writer_request']is True and terminal['all_start_poll_terminal_returns_required']is True,'full actual terminal before writer request')
app=obj(T/'selected-source-applicability.json');app_root=obj(app['root_review']['path'],app['root_review']['sha256'])
for key in ('author_record','independent_review','root_review','historical_acceptance_contract','selected_acceptance_contract'):check(CHECKED.get(app[key]['path'])==app[key]['sha256'],'applicability explicit binding '+key)
check(len(app_root['checked_files'])==22 and all(manifest['checked_files'].get(p)==d for p,d in app_root['checked_files'].items()),'all twenty-two applicability root context pins in source manifest')
check(app['selected_acceptance_contract']==params['descriptors']['preparation_acceptance_contract'],'selected V8 contract consistent')
v7=obj(app['historical_acceptance_contract']['path']);v8=obj(app['selected_acceptance_contract']['path'])
check({k for k in v7 if v7[k]!=v8[k]}=={'tool_terminal_collection_path'}and set(v7)==set(v8),'only acceptance contract collection path changed')
writer=obj(params['descriptors']['writer_root']['path']);closure=obj(H/'writer-closure-requirements.json')
check(closure['required_writer_root_checked_files']==writer['checked_files']and len(writer['checked_files'])==46,'exact forty-six writer root pins retained as obligation')
check(manifest['required_writer_root_context_bound_without_dereference']==writer['checked_files']and manifest['root_writer_context_map_dereferenced']is False,'writer closure scope accurately recorded without recursive payload reads')
delta=obj(T/'generator-delta.json');original=raw(H/'build-source.py').decode();shadow=raw(T/'build-source.shadow-corrected.py').decode();retry=raw(T/'build-source.py').decode()
d=delta['shadow_change'];check(original.count(d['old'])==d['count']and original.replace(d['old'],d['new'])==shadow,'exact original loop-shadow correction only')
rendered=shadow
for d in delta['retry_literal_changes']:
 check(rendered.count(d['old'])==d['count'],'closed retry literal occurrence '+d['old']);rendered=rendered.replace(d['old'],d['new'])
check(rendered==retry,'all retry generator source changes exactly accounted')
failed=obj(H/'attempt01-generation-tool-return.json');check(failed['tool_result']['exit_code']==1 and failed['tool_result']['chunk_id']=='827f83'and 'exact source parameter fields'in failed['tool_result']['output'],'original generator failure retained honestly')
for name,count in [('main-handoff-tests-results.json',31),('generator-tests-results.json',104),('candidate-test-results.json',124)]:
 j=obj(T/name);check(j['checks_passed']==len(j['checks'])==count,'authenticated author checks '+name)
generation_return=obj(T/'generation-tool-return.json');check(generation_return['tool_result']['exit_code']==0 and generation_return['tool_result']['chunk_id']=='adc748','exact successful generation tool return')
check(json.loads(generation_return['tool_result']['output'])['source']==contract['source'],'successful generation source binding')
# Execute only exact selected utility and validator definitions, with in-memory records.
builder_source=raw(g['SOURCES']['builder'][0]).decode()
builder=selected(builder_source,{'require','exact','descriptor','utc','false'},{'ROOT','FALSE','PYTHON','PYTHON_SHA'},{'Path':Path,'re':re,'datetime':datetime})
capture_source=raw(g['SOURCES']['capture'][0]).decode()
capture=selected(capture_source,{'need','validate_map'},{'ROOT','PYTHON','PYTHON_SHA','MAX_FILES'},{'PurePosixPath':PurePosixPath,'re':re})
modules={'builder':builder,'capture':capture}
required={str(H/'review.py'):SHA,**{str(p):h for p,h in g['SOURCES'].values()},**g['BOOTSTRAP_SOURCES']}
allpins={**required,**writer['checked_files'],**app_root['checked_files'],**{app[k]['path']:app[k]['sha256']for k in ('author_record','independent_review','root_review')}}
review={'issuer':'root','source_review_passed':True,'blocking_findings':[],'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False,'checked_files':dict(allpins)}
g['source_clearance'](review,SHA,dict(allpins),modules);check(True,'real source clearance accepts complete in-memory writer and applicability closure')
for p in (str(H/'review.py'),next(iter(writer['checked_files'])),app['root_review']['path'],next(iter(app_root['checked_files']))):
 pins=dict(allpins);pins.pop(p);reject(lambda:g['source_clearance'](review,SHA,pins,modules),'source clearance missing closure '+p)
 pins=dict(allpins);pins[p]='0'*64;reject(lambda:g['source_clearance'](review,SHA,pins,modules),'source clearance mismatch '+p)
for key,val in [('issuer','peer'),('source_review_passed',1),('blocking_findings',['x']),('execution_authorization',0),('compiler_launch_authorized',0),('proof_acceptance',0),('full_port_complete',0)]:
 v=copy.deepcopy(review);v[key]=val;reject(lambda:g['source_clearance'](v,SHA,allpins,modules),'typed source review '+key)
v=copy.deepcopy(review);v['checked_files'].pop(str(H/'review.py'));reject(lambda:g['source_clearance'](v,SHA,allpins,modules),'source omitted from checked map')
fixture=copy.deepcopy(capsule);fixture['recorded_utc']='2026-12-11T00:00:00+00:00'
for key in ('actual_review_authorized','all_relevant_controls_listed','no_intervening_command_jobs'):fixture[key]=True
for key in anchors:
 if fixture[key]['sha256']is None:fixture[key]['sha256']='a'*64
fixture['input_refs']={**allpins,**g['REQUIRED_CONTROL_PINS'],**{fixture[k]['path']:fixture[k]['sha256']for k in anchors},str(g['ROOT_PREPARATION_ACCEPTANCE']):'b'*64}
out=g['capsule_pins'](copy.deepcopy(fixture),'c'*64,SHA,modules);check(out[str(g['CAPSULE'])]=='c'*64 and len(out)==len(fixture['input_refs'])+1,'real capsule predicate accepts owned fictional complete anchors')
for key in anchors:
 v=copy.deepcopy(fixture);v['input_refs'].pop(v[key]['path']);reject(lambda:g['capsule_pins'](v,'c'*64,SHA,modules),'missing capsule anchor '+key)
for name,(p,d)in g['SOURCES'].items():
 v=copy.deepcopy(fixture);v['input_refs'][str(p)]='d'*64;reject(lambda:g['capsule_pins'](v,'c'*64,SHA,modules),'capsule fixed dependency mismatch '+name)
for key in ('actual_review_authorized','all_relevant_controls_listed','no_intervening_command_jobs'):
 v=copy.deepcopy(fixture);v[key]=1;reject(lambda:g['capsule_pins'](v,'c'*64,SHA,modules),'capsule primitive true '+key)
for key in ('proof_acceptance','full_port_complete'):
 v=copy.deepcopy(fixture);v[key]=0;reject(lambda:g['capsule_pins'](v,'c'*64,SHA,modules),'capsule primitive false '+key)
for p in (g['CAPSULE'],g['REPORT'],g['GATE'],g['OUT']/'fictional-future.json'):
 v=copy.deepcopy(fixture);v['input_refs'][str(p)]='d'*64;reject(lambda:g['capsule_pins'](v,'c'*64,SHA,modules),'future self-cycle '+str(p))
v=copy.deepcopy(fixture);v['input_refs'].pop(str(g['ROOT_PREPARATION_ACCEPTANCE']));reject(lambda:g['capsule_pins'](v,'c'*64,SHA,modules),'missing future acceptance binding')
for value in (True,False,0.0,-1,'0',None):reject(lambda:g['integer'](value,'fictional count'),'nonprimitive count '+repr(value))
check(g['integer'](0,'fictional count')==0 and g['integer'](7719,'fictional count')==7719,'primitive nonnegative counts accepted')
# The acceptance predicate gets a small fictional preparation and a retained-reader stub.
post=selected(raw(g['SOURCES']['post'][0]).decode(),{'same','canon'},env={'json':json})
prep=selected(raw(g['SOURCES']['preparation'][0]).decode(),{'need','utc_time'},env={'datetime':datetime});prep.update(EXPECTED_FILES=2,EXPECTED_BYTES=5)
modules.update(post=post,preparation=prep)
original={'history_ref':{'path':str(O/'fictional-history.json'),'sha256':'e'*64},'complete_input_refs':{'a':1,'b':2,'c':3}}
collection={'session_id':13,'recorded_utc':'2026-12-10T23:58:00+00:00'}
accepted={k:False for k in g['PREPARATION_ACCEPTANCE_FIELDS'].split()}
accepted.update(schema='persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2',issuer='root',recorded_utc='2026-12-10T23:59:00+00:00',actual_tool_session=13,actual_tool_terminal_exit_code=0,input_count=2,input_bytes_per_pass=5,complete_input_count_with_history=3,preparation_result=fixture['original_preparation'],history=original['history_ref'],tool_terminal_collection=fixture['preparation_collection'])
for k in ('actual_tool_terminal_collected','actual_full_preparation_accepted','exact_reviewed_dispatch_and_full_collection_verified','both_complete_input_pass_journals_verified'):accepted[k]=True
accepted['checked_files']={accepted[k]['path']:accepted[k]['sha256']for k in ('preparation_result','history','tool_terminal_collection')}
class FictionalRetained:
 def __init__(self,v):self.value=v;self.pins=dict(accepted['checked_files']);self.reads=[]
 def at(self,p):return self.value
 def raw(self,d):self.reads.append(d);return b'owned fictional metadata'
retained=FictionalRetained(copy.deepcopy(accepted));g['verify_preparation_acceptance'](fixture,original,collection,retained,modules);check(len(retained.reads)==3,'real acceptance predicate checks all three fictional anchors')
for key,val in [('actual_tool_terminal_exit_code',False),('actual_tool_session',True),('input_count',2.0),('input_bytes_per_pass',True),('complete_input_count_with_history',3.0),('actual_full_preparation_accepted',1),('compiler_launch_authorized',0),('full_port_complete',0),('recorded_utc','2026-12-11T00:01:00+00:00')]:
 v=copy.deepcopy(accepted);v[key]=val;reject(lambda:g['verify_preparation_acceptance'](fixture,original,collection,FictionalRetained(v),modules),'typed acceptance '+key)
v=copy.deepcopy(accepted);v['checked_files'][str(O/'unretained-fictional.json')]='f'*64;reject(lambda:g['verify_preparation_acceptance'](fixture,original,collection,FictionalRetained(v),modules),'acceptance omitted evidence closure')
for p in sorted(O.glob('*tool-return.json')):raw(p)
raw(O/'read-probe-failure-note.json');raw(Path(__file__).resolve())
result={'schema':'persistent_string_promotion_final_boundary_driver_v4_independent_source_checks_v1','checks_passed':len(CHECKS),'checks':CHECKS,'checked_files':dict(sorted(CHECKED.items())),'file_sizes':SIZES,'source':contract['source'],'all22_definitions_byte_identical':True,'changed_globals':sorted(changed),'author_tests_authenticated_not_rerun':259,'writer_root_checked_files_required_in_future_root_review':writer['checked_files'],'applicability_root_checked_files_required_in_future_root_review':app_root['checked_files'],'selected_source_applicability':app,'scope':'Finite source and metadata authentication; exact selected pure source predicates with owned in-memory fictional records. No physical payload reads, full prepare, capture, scan, production main, command jobs, or compiler execution. Writer nested context map is authenticated as a future root closure obligation, not recursively read here.','execution_authorization':False,'compiler_launch_authorized':False,'actual_boundary_review_passed':False,'current_process_absence_observed':False,'gate_issued':False,'proof_acceptance':False,'full_port_complete':False}
encoded=(json.dumps(result,sort_keys=True,indent=2)+'\n').encode();(O/'results.json').open('xb').write(encoded)
print(json.dumps({'checks_passed':len(CHECKS),'checked_file_count':len(CHECKED),'max_metadata_bytes':max(SIZES.values()),'results_sha256':hashlib.sha256(encoded).hexdigest(),'full_port_complete':False},sort_keys=True))
