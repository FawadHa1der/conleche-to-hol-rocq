"""Narrow successor source review; no capture/acceptance/issuer entrypoints execute."""
import ast,copy,hashlib,json,re,shlex,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-boundary-preparation-source-v7';B=E/'persistent-string-promotion-boundary-preparation-source-v6';A=H/'acceptance';I=E/'persistent-string-promotion-boundary-preparation-root-launch-v8';O=Path(__file__).parent
checks=[];checked={}
def read(p,h=None):
 p=Path(p);s=p.lstat();assert p.is_relative_to(C)and stat.S_ISREG(s.st_mode)and s.st_size<=16*2**20;b=p.read_bytes();t=p.lstat();assert all(getattr(s,k)==getattr(t,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'));d=hashlib.sha256(b).hexdigest();assert h is None or d==h,(str(p),d,h);assert str(p)not in checked or checked[str(p)]==d;checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def check(n,v):
 assert v,n
 checks.append(n)
def reject(n,fn):
 try:fn()
 except (ValueError,KeyError,TypeError,AssertionError):checks.append(n)
 else:raise AssertionError(n+' accepted')
def defs(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def assignments(t):return {n.targets[0].id:n for n in t.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
def select(s):
 ns={};t=ast.parse(s);nodes=[n for n in t.body if isinstance(n,(ast.Import,ast.ImportFrom,ast.Assign))or isinstance(n,ast.FunctionDef)and n.name!='main'];exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pure generator definitions only>','exec'),ns);assert 'main'not in ns;return ns
assert len(sys.argv)==2 and re.fullmatch('[0-9a-f]{64}',sys.argv[1])
candidatepath=C/'persistent-string-promotion-boundary-preparation-source-candidate-v7.json';candidate=doc(candidatepath,sys.argv[1]);manifest=doc(candidate['manifest']['path'],candidate['manifest']['sha256']);freeze=doc(candidate['freeze']['path'],candidate['freeze']['sha256'])
for p,h in manifest['checked_files'].items():read(p,h)
check('all finite author manifest pins rehashed',len(manifest['checked_files'])>30)
check('source candidate freeze binds both concrete sources',candidate['source']==freeze['source']==ref(H/'prepare.py')and candidate['acceptance_helper']==freeze['acceptance_helper']==ref(A/'confirm-preparation.candidate.py')and freeze['manifest']==candidate['manifest']and candidate['ready']is False)
prior=doc(C/'persistent-string-promotion-boundary-preparation-independent-source-review-v6.json','2aafa0c19f122090f284dfacae7d959d3030e1ad0c05faafe78e3f22ce67055c')
check('prior191 source checks bound as historical evidence without rerun',prior['source_review_passed']is True and prior['blocking_findings']==[]and prior['verification']['independent_total_checks']==191 and prior['source']['sha256']=='cc76dc0d3001ae121c5b234a8a98c463fd3327b544cf8d77ce311a9c77cfdd00')
parameters=doc(H/'PARAMETERS.resolved.json');ap=doc(A/'PARAMETERS.resolved.json');g=select(read(H/'build-v7.py'));a=select(read(A/'build-acceptance.py'))
binding=doc(parameters['binding']['path'],'901088aa25be4a5260e53135d94b3afce3f78208e9354c1b53ae51fff488e5ac');selection=doc(parameters['selection_root_review']['path'],'b31cac446275bff2cf181488f77d4497ad10b1cf7068f76c15f632ac6d0b91de');matroot=doc(parameters['materializer_root_review']['path'],'e36f17b3559704658800fb9a07eaa101414d656acbb7d10899180b2639f0f280')
g['validate_metadata'](parameters,binding,selection,matroot)
check('new selection7719 and byte declaration exactly bound without traversal',len(binding['input_refs'])==parameters['expected_input_count']==candidate['expected_input_count']==7719 and parameters['expected_input_bytes']==candidate['expected_input_bytes']==1666193488 and candidate['binding']==parameters['binding']==selection['binding']and candidate['selection_root_review']==parameters['selection_root_review']==ref(parameters['selection_root_review']['path']))
read(selection['independent_review']['path'],selection['independent_review']['sha256']);accountability=doc(selection['failure_accountability']['path'],'143aef81c461e097b6f97dd04d0a518b44fd8e624d439b63a09f1c74f59acca0')
check('corrected root selection explicitly retains failed predecessor and restored source',selection['supersedes_selection_root_review']['sha256']=='e0de38303eef9f7a96276b7aac8c0812f2a43172f0e46cd99581b1c60d20b39f'and selection['physical_validator_modified']is False and accountability['failure_accountability_review_passed']is True and accountability['actual_full_preparation_accepted']is False and binding['input_refs'][selection['canonical_historical_source_restored']['path']]==selection['canonical_historical_source_restored']['sha256']=='f339b4b5da80409383360928742a783b7c1c5010b04aa20a9f7f93c6cbfc2f9d')
old=read(B/'prepare.py','cc76dc0d3001ae121c5b234a8a98c463fd3327b544cf8d77ce311a9c77cfdd00').decode();new=read(H/'prepare.py').decode();ot=ast.parse(old);nt=ast.parse(new);oa=assignments(ot);na=assignments(nt)
check('all25 capture definitions unchanged',len(defs(old))==25 and defs(old)==defs(new))
for name in sorted(defs(old)):check('unchanged capture '+name,defs(old)[name]==defs(new)[name])
expected=set('SELF ATTEMPT REQUEST RUNNER_REVIEW BINDING BINDING_SHA EXPECTED_FILES EXPECTED_BYTES'.split());changed={k for k in oa if ast.dump(oa[k])!=ast.dump(na[k])}
check('exact8 capture globals changed',set(oa)==set(na)and changed==expected)
def remainder(t):return ast.dump(ast.Module(body=[n for n in t.body if not isinstance(n,ast.Assign)or len(n.targets)!=1 or not isinstance(n.targets[0],ast.Name)or n.targets[0].id not in expected],type_ignores=[]))
check('all remaining capture AST unchanged',remainder(ot)==remainder(nt))
check('MAT6 and bindings6 globals retain exact prior bytes',all(ast.get_source_segment(old,oa[k])==ast.get_source_segment(new,na[k])for k in ('DEST','MATERIALIZER','MATERIALIZER_SHA','MATERIALIZER_REVIEW','MATERIALIZER_REVIEW_SHA')))
rendered,conserve=g['generate_source'](old,parameters);check('concrete capture exact generator output and conservation',rendered==new and conserve==doc(H/'conservation.json'))
globals_ns={'Path':Path};exec(compile(ast.Module(body=[n for n in nt.body if isinstance(n,ast.Assign)],type_ignores=[]),'<capture static globals only>','exec'),globals_ns)
check('new source attempt request review binding and counters exact',globals_ns['SELF']==H/'prepare.py'and globals_ns['ATTEMPT']==E/'persistent-string-promotion-boundary-preparation-v8'and globals_ns['REQUEST']==C/'persistent-string-promotion-boundary-preparation-root-disposition-v8.json'and globals_ns['RUNNER_REVIEW']==C/'persistent-string-promotion-boundary-preparation-root-source-review-v7.json'and str(globals_ns['BINDING'])==parameters['binding']['path']and globals_ns['BINDING_SHA']==parameters['binding']['sha256']and (globals_ns['EXPECTED_FILES'],globals_ns['EXPECTED_BYTES'])==(7719,1666193488))
command=doc(H/'command-template.json');request=doc(H/'root-request-template.json');terminal=doc(H/'terminal-collection-contract.json');previous_templates=[doc(B/n)for n in ('command-template.json','root-request-template.json','terminal-collection-contract.json')]
check('all concrete new templates exactly derived',g['derive_templates'](ref(H/'prepare.py'),parameters,*previous_templates)==(command,request,terminal))
argv=command['argv'];check('exact9 argv2394-byte loader duplicate source SHA and null request',len(argv)==9 and argv[:5]==previous_templates[0]['argv'][:5]and len(argv[4].encode())==2394 and hashlib.sha256(argv[4].encode()).hexdigest()=='3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694'and argv[5:]==[str(H/'prepare.py'),checked[str(H/'prepare.py')],checked[str(H/'prepare.py')],None])
check('request still10fields unissued and source review unresolved',len(request)==10 and set(request)==set(previous_templates[1])and request['issued_utc']is None and request['runner_root_source_review']=={'path':str(globals_ns['RUNNER_REVIEW']),'sha256':None})
check('strict timed terminal contract unchanged except two fresh paths',{k:v for k,v in terminal.items()if k not in ('collection_path','outcome_path')}=={k:v for k,v in previous_templates[2].items()if k not in ('collection_path','outcome_path')}and terminal['poll_fields']==['tool','arguments','tool_result','recorded_utc']and terminal['collection_path']==str(I/'tool-terminal-collection.json')and terminal['outcome_path']==str(globals_ns['ATTEMPT']/'outcome.json'))

abase=read(B/'acceptance/confirm-preparation.candidate.py','49131a557faecde4d07b9def6ad59e22cb491c07ccc342f3666bdf4dff6aa47f').decode();anew=read(A/'confirm-preparation.candidate.py').decode();history=doc(ap['selected_history']['path'],ap['selected_history']['sha256']);contract=doc(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v8.json','1a115ef74dc468cf4032004c5cb49a23b790a8990188e2264bb937fc329b8a3d')
a['validate_metadata'](ap,command,terminal,binding,history,contract)
check('new acceptance metadata declares same7719 and bytes',ap['binding']==parameters['binding']and ap['input_count']==7719 and ap['input_bytes']==1666193488 and ap['command_template']==ref(H/'command-template.json')and ap['terminal_contract']==ref(H/'terminal-collection-contract.json'))
check('unchanged7 jobs467 leaders42 controls six sessions plus null',len(history['jobs'])==7 and len(history['leaders'])==467 and len(history['control_pids'])==42 and history['jobs']==binding['post_disposition_jobs']and sorted(j['session_id']for j in history['jobs']if j['session_id']is not None)==ap['post_disposition_sessions']==[35992,46479,64642,72360,73700,87689]and sum(j['session_id']is None for j in history['jobs'])==1)
check('all4 acceptance definitions unchanged',len(defs(abase))==4 and defs(abase)==defs(anew))
values={'persistent-string-promotion-boundary-preparation-root-launch-v7':'persistent-string-promotion-boundary-preparation-root-launch-v8','persistent-string-promotion-boundary-preparation-v7':'persistent-string-promotion-boundary-preparation-v8','persistent-string-promotion-boundary-preparation-source-v6':'persistent-string-promotion-boundary-preparation-source-v7','persistent-string-promotion-boundary-preparation-root-disposition-v7.json':'persistent-string-promotion-boundary-preparation-root-disposition-v8.json','b40d35be08ab40643e65c0f2ceeff6b010d95d7405bd33e2cc7f05faca20c405':checked[str(H/'command-template.json')],'4b2e38361db2780c2da4c392b8dff86e5b20bac31dcfe28354ee85459b8abb46':checked[str(H/'terminal-collection-contract.json')],'persistent-string-promotion-boundary-selection-v7-draft/boundary-bindings.draft.json':'persistent-string-promotion-boundary-selection-v8-draft/boundary-bindings.draft.json','e1a168fdf3ebc5b3cbcef2b9cf6103eeeca3cee4e3ada103fb4262d92fb0f683':parameters['binding']['sha256'],'persistent-string-promotion-boundary-selection-v7-draft/history-selection.json':'persistent-string-promotion-boundary-selection-v8-draft/history-selection.json','5accba5115bb6312887c6cb6abee330909a296904d0561561f63b3c2f24abf8a':ap['selected_history']['sha256'],'persistent-string-promotion-boundary-preparation-acceptance-contract-v7.json':'persistent-string-promotion-boundary-preparation-acceptance-contract-v8.json','f283b7bcb1758d04bdf91f05b6483842cce416a0492d85058abd04c99a2b4e0c':checked[str(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v8.json')],7570:7719,1638318523:1666193488,7571:7720};hits={k:0 for k in values}
class ClosedLiterals(ast.NodeTransformer):
 def visit_Constant(self,n):
  if type(n.value)in (str,int)and n.value in values:hits[n.value]+=1;n.value=values[n.value]
  return n
expected_ast=ClosedLiterals().visit(ast.parse(abase));check('acceptance exact21 independently enumerated literal changes',ast.dump(expected_ast)==ast.dump(ast.parse(anew))and hits=={k:(4 if k in (7570,1638318523)else 1)for k in values}and sum(hits.values())==21)
arender,aconserve=a['generate_source'](abase,ap);check('acceptance source bytes and conservation exact',arender==anew and aconserve==doc(A/'conservation.json'))
check('actual acceptance destination and strict post validator unchanged',anew.count('persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json')==abase.count('persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json')==2 and "35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3"in anew and 'untimed'not in anew)

issuer_old=read(E/'persistent-string-promotion-boundary-preparation-root-launch-v7/issue-request.py','a332501ea9ea64e1dd33d7c39cc4da104438b991e005bb07f74ef586b3e09954').decode();issuer_new=read(I/'issue-request.py').decode();issuer_derivation=doc(H/'issuer-generation.json')
pathchanges=[('boundary-preparation-source-v6','boundary-preparation-source-v7'),('boundary-preparation-root-launch-v7','boundary-preparation-root-launch-v8'),('boundary-preparation-root-source-review-v6.json','boundary-preparation-root-source-review-v7.json'),('boundary-preparation-root-disposition-v7.json','boundary-preparation-root-disposition-v8.json'),('boundary-preparation-v7','boundary-preparation-v8')];ir=issuer_old
for x,y in pathchanges:assert ir.count(x)==1;ir=ir.replace(x,y)
check('issuer only5 fresh generation path substitutions',ir==issuer_new and issuer_derivation['source']==ref(I/'issue-request.py')and issuer_derivation['request_issued']is False)
check('both issuer functions unchanged and bindingsV6 preserved',len(defs(issuer_old))==2 and defs(issuer_old)==defs(issuer_new)and 'persistent-string-promotion-boundary-bindings-v6'in issuer_new)

app_rootpath=C/'persistent-string-promotion-capture-v8-source-applicability-root-review-v1.json';app_root=doc(app_rootpath,'c8df6b0312d81da02faaf77c90e1af7862b831f35333b3f6f7335271cc92b7cf');app_peer=doc(app_root['independent_review']['path'],'f7f148523b1995129d4c4bc0e2200a27667e3b63c48ef6fa17ede63b3c617f48');app_author=doc(app_root['author_record']['path'],'923b00cc3c0a2d1184459d88e4282e20b68c70ee16f9801dc1338a922bf8ae07')
check('explicit V8 applicability author peer and root clearances bound',app_root['source_applicability_review_passed']is app_peer['source_applicability_review_passed']is True and app_root['blocking_findings']==app_peer['blocking_findings']==[]and app_root['author_record']==app_peer['source_applicability_record']and all(d['selected_acceptance_contract']==candidate['acceptance_contract']==ref(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v8.json')for d in (app_root,app_peer,app_author)))
check('historical V7 selection fields and future driver closure remain explicit',all(d['frozen_review_current_acceptance_contract_fields_are_historical_V7']is True and d['future_driver_root_review_and_capsule_must_bind_applicability_record_and_independent_root_clearance']is True for d in (app_root,app_peer,app_author))and app_peer['independent_checks_passed']==69)

# Focused in-memory successor routing/census cases; prior full typed suite is bound.
fp=copy.deepcopy(parameters);fp['binding']['sha256']='a'*64;fp['selection_root_review']['sha256']='b'*64;fp['expected_input_count']=2;fp['expected_input_bytes']=13;g['validate_parameters'](fp);check('tiny fictional V7 parameters accepted',True)
for field,value in [('expected_input_count',True),('expected_input_count',2.0),('expected_input_count',8193),('expected_input_bytes',True),('expected_input_bytes',13.0),('expected_input_bytes',2**31+1),('proof_acceptance',0)]:
 bad=copy.deepcopy(fp);bad[field]=value;reject('capture successor typed parameter '+field+' '+repr(value),lambda bad=bad:g['validate_parameters'](bad))
for key in ('binding','selection_root_review'):
 bad=copy.deepcopy(fp);bad[key]['path']=bad[key]['path'].replace('-v8-draft','-v7-draft').replace('review-v7.json','review-v6.json');reject('capture prior route refused '+key,lambda bad=bad:g['validate_parameters'](bad))
bad=copy.deepcopy(fp);bad['materializer_root_review']['sha256']='0'*64;reject('unchanged MAT review exact SHA required',lambda:g['validate_parameters'](bad))
reject('pending source parameters still refuse',lambda:g['validate_parameters'](doc(H/'PARAMETERS.pending.json')))
fa=copy.deepcopy(ap);fa.update(input_count=2,input_bytes=13)
for key in ('command_template','terminal_contract','binding','selected_history'):fa[key]['sha256']='a'*64
a['validate_parameters'](fa);check('tiny fictional acceptance successor parameters accepted',True)
for field,value in [('input_count',True),('input_bytes',13.0),('leader_count',467.0),('control_count',True),('post_disposition_sessions',[35992,46479,72360,87689]),('actual_root_request',{}),('actual_outcome',{}),('proof_acceptance',0)]:
 bad=copy.deepcopy(fa);bad[field]=value;reject('acceptance successor parameter '+field,lambda bad=bad:a['validate_parameters'](bad))
for key in ('command_template','terminal_contract','binding','selected_history'):
 bad=copy.deepcopy(fa);bad[key]['path']=bad[key]['path'].replace('source-v7','source-v6').replace('-v8-draft','-v7-draft');reject('acceptance prior route refused '+key,lambda bad=bad:a['validate_parameters'](bad))
check('author and selected reviews retain no runtime authority',all(d[k]is False for d in (candidate,freeze,manifest,parameters,ap,app_root,app_peer)for k in ('execution_authorization','proof_acceptance','full_port_complete')))

# Every author's dispatch wrapper is metadata evidence; never dispatch its command.
dispatch_count=0
for p in sorted(H.rglob('*.json')):
 if p.name.endswith('dispatch.json')or p.name.endswith('tool-return.json'):
  record=doc(p)
  if set(record)>={'tool','arguments','tool_result'}:
   result=record['tool_result'];check('retained bounded source command '+str(p.relative_to(H)),record['tool']=='exec_command'and record['arguments']['workdir']==str(R)and result['exit_code']==0 and 'session_id'not in result);dispatch_count+=1
check('author source-generation and freeze dispatch records present',dispatch_count>=5)
for directory,script,budget,chunk in [(H,'build-v7.py',5000,'bb4f14'),(A,'build-acceptance.py',3500,'6eb17f')]:
 dispatch=doc(directory/'generation-dispatch.json');record=doc(directory/'source-generation.json');args=['python','-I','-B',str((directory/script).relative_to(R)),'--parameters-path',str(directory/'PARAMETERS.resolved.json'),'--parameters-sha256',checked[str(directory/'PARAMETERS.resolved.json')]]
 check('exact source generation command and output '+directory.name,shlex.split(dispatch['arguments']['cmd'])==args and dispatch['arguments']=={'cmd':dispatch['arguments']['cmd'],'workdir':str(R),'max_output_tokens':budget}and dispatch['tool_result']['chunk_id']==chunk and json.loads(dispatch['tool_result']['output'])==record)
 for value in doc(directory/'source-metadata-reads.json'):check('explicit source metadata read '+Path(value['path']).name,checked[value['path']]==value['sha256'])
idisp=doc(H/'issuer-generation-dispatch.json');check('exact issuer source terminal binds generation record',idisp['tool_result']['chunk_id']=='9bec69'and json.loads(idisp['tool_result']['output'])==issuer_derivation)
fdisp=doc(H/'freeze-dispatch.json');fo=json.loads(fdisp['tool_result']['output']);check('exact freeze terminal binds candidate manifest source and issuer',fdisp['tool_result']['chunk_id']=='61c27f'and fo['candidate']==ref(candidatepath)and fo['manifest']==candidate['manifest']and fo['freeze']==candidate['freeze']and fo['source']==candidate['source']and fo['acceptance_helper']==candidate['acceptance_helper']and fo['request_issuer']==ref(I/'issue-request.py')and fo['source_control_files']==len(manifest['checked_files'])==60)
for directory,filename,countfield,count,dispatchname in [(H,'generator-fictional-results.json','total',52,'generator-fictional-dispatch.json'),(A,'source-test-results.json','count',50,'source-tests-tool-return.json')]:
 report=doc(directory/filename);dispatch=doc(directory/dispatchname);output=json.loads(dispatch['tool_result']['output']);check('retained author'+str(count)+' fictional cases bound',report[countfield]==len(report['cases'])==count and output=={k:v for k,v in report.items()if k!='cases'})
read(O/'review-source.py');read(O/'review-attempt01-tool-return.json');read(__file__)
out={'schema':'promotion_capture_v7_independent_successor_source_checks_v1','reviewer':'gen5_actual_peer_resume','checks':checks,'checks_passed':len(checks),'checked_files':checked,'author_source_file_count':len(manifest['checked_files']),'prior191_capture_source_checks_bound_not_rerun':True,'prior69_applicability_checks_bound_not_rerun':True,'source_review_passed':True,'blocking_findings':[],'scope':'Exact8 capture globals/all25 definitions,21 acceptance literals/all4 definitions,5 issuer paths/all2 definitions, explicit selectedV8 applicability closure and new7719 bounded metadata declarations. Tiny in-memory successor parameter fixtures only; no payload maps traversed or production entrypoints executed.','binding_metadata_read':True,'binding_input_payloads_read_or_statted':False,'actual_capture_or_acceptance_or_request_issued':False,'actual_process_or_resource_calls':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
with(O/'results.json').open('x')as f:json.dump(out,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'checks_passed':len(checks),'checked_files':len(checked),'source_review_passed':True,'full_port_complete':False}))
