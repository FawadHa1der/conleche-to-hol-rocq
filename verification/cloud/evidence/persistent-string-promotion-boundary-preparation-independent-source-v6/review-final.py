"""Final finite source review; capture, helper and issuer are parsed, never executed."""
import ast,copy,hashlib,json,shlex,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-boundary-preparation-source-v6';A=H/'acceptance';B=E/'persistent-string-promotion-boundary-preparation-source-v5';O=Path(__file__).parent
checks=[];checked={}
def read(p,h=None):
 p=Path(p);s=p.stat();assert p.is_relative_to(C)and stat.S_ISREG(s.st_mode)and not p.is_symlink()and s.st_size<=16*2**20
 b=p.read_bytes();t=p.stat();assert all(getattr(s,k)==getattr(t,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'))
 d=hashlib.sha256(b).hexdigest();assert h is None or d==h,(str(p),d,h);assert str(p)not in checked or checked[str(p)]==d;checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def check(n,v):
 assert v,n
 checks.append(n)
def definitions(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def select(raw):
 t=ast.parse(raw);nodes=[n for n in t.body if isinstance(n,(ast.Import,ast.ImportFrom,ast.Assign))or(isinstance(n,ast.FunctionDef)and n.name!='main')];ns={};exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pure source generator definitions only>','exec'),ns);assert 'main'not in ns;return ns
scaffold=doc(O/'scaffold-results.json');tool=doc(O/'scaffold-tool-return.json')
for p,h in scaffold['checked_files'].items():read(p,h)
check('retained128 independent scaffold checks passed without final clearance',scaffold['checks_passed']==len(scaffold['checks'])==128 and scaffold['source_review_passed']is False and scaffold['blocking_findings']==[]and tool['tool_result']['chunk_id']=='5662c3'and tool['tool_result']['exit_code']==0 and json.loads(tool['tool_result']['output'])=={'checks_passed':128,'checked_files':7,'final_source_review_passed':False,'full_port_complete':False})
manifest=doc(H/'manifest.json','c96298911d6472605d5973742e9e6d230bdbff3c61a9424591c0a52162b56fab')
for p,h in manifest['checked_files'].items():read(p,h)
check('all41 author source and bounded metadata pins rehashed',len(manifest['checked_files'])==41)
freeze=doc(H/'freeze.json','64b09e03e4d4ac43c70bbb72402fc0d9dd52b3dadbfd02c7ec0a204191752245')
candidate=doc(C/'persistent-string-promotion-boundary-preparation-source-candidate-v6.json','2af4c009e921e9eed4626aa986c2f1e28f085c3926617d572fe22c73732cc820')
check('frozen source candidate binds exact manifest freeze and both sources',candidate['manifest']==freeze['manifest']==ref(H/'manifest.json')and candidate['freeze']==ref(H/'freeze.json')and candidate['source']==freeze['source']==ref(H/'prepare.py')and candidate['acceptance_helper']==freeze['acceptance_helper']==ref(A/'confirm-preparation.candidate.py')and candidate['ready']is False)
g=select(read(H/'build-v6.py'));a=select(read(A/'build-acceptance.py'));parameters=doc(H/'PARAMETERS.resolved.json');ap=doc(A/'PARAMETERS.resolved.json');generation=doc(H/'source-generation.json');ag=doc(A/'source-generation.json')
binding=doc(**{'p':parameters['binding']['path'],'h':parameters['binding']['sha256']});selection=doc(parameters['selection_root_review']['path'],'e0de38303eef9f7a96276b7aac8c0812f2a43172f0e46cd99581b1c60d20b39f');matroot=doc(parameters['materializer_root_review']['path'],parameters['materializer_root_review']['sha256'])
g['validate_metadata'](parameters,binding,selection,matroot)
check('final source selection metadata validates without payload traversal',parameters['binding']['sha256']=='e1a168fdf3ebc5b3cbcef2b9cf6103eeeca3cee4e3ada103fb4262d92fb0f683'and parameters['binding']==candidate['binding']==manifest['externally_declared_binding']and parameters['selection_root_review']==candidate['selection_root_review']==ref(parameters['selection_root_review']['path'])and parameters['expected_input_count']==candidate['expected_input_count']==len(binding['input_refs'])==7570 and parameters['expected_input_bytes']==candidate['expected_input_bytes']==1638318523)
read(selection['independent_review']['path'],selection['independent_review']['sha256']);matpeer=doc(matroot['independent_source_review']['path'],matroot['independent_source_review']['sha256'])
check('MAT6 final root independent and source chain',matroot['source']==matpeer['source']==parameters['materializer']and matroot['source_review_passed']is matpeer['source_review_passed']is True and matroot['blocking_findings']==matpeer['blocking_findings']==[]and all(d[k]is False for d in (matroot,matpeer)for k in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete')))
source=read(H/'prepare.py','cc76dc0d3001ae121c5b234a8a98c463fd3327b544cf8d77ce311a9c77cfdd00').decode();old=read(B/'prepare.py','17f8d48185a01286518361aea1582f75400b313fea87ccf208e636fa0143806e').decode();ot=ast.parse(old);nt=ast.parse(source)
check('all25 capture definitions byte-identical',len(definitions(old))==25 and definitions(old)==definitions(source))
for name in sorted(definitions(old)):check('capture unchanged '+name,definitions(old)[name]==definitions(source)[name])
def assignments(t):return {n.targets[0].id:n for n in t.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
oa=assignments(ot);na=assignments(nt);changed={k for k in oa if ast.dump(oa[k])!=ast.dump(na[k])};expected=set('SELF ATTEMPT DEST REQUEST RUNNER_REVIEW BINDING BINDING_SHA MATERIALIZER MATERIALIZER_SHA MATERIALIZER_REVIEW MATERIALIZER_REVIEW_SHA EXPECTED_FILES EXPECTED_BYTES'.split())
check('capture exactly13 globals changed',set(oa)==set(na)and changed==expected)
def strip(t):return ast.Module(body=[n for n in t.body if not(isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in expected)],type_ignores=[])
check('capture all remaining module AST unchanged',ast.dump(strip(ot))==ast.dump(strip(nt)))
rerender,conserve=g['generate_source'](old,parameters);check('capture generated bytes and conservation exact',rerender==source and conserve==doc(H/'conservation.json'))
globals_ns={'Path':Path};exec(compile(ast.Module(body=[n for n in nt.body if isinstance(n,ast.Assign)],type_ignores=[]),'<capture static assignments only>','exec'),globals_ns)
check('capture exact binding MAT counters and output routes',globals_ns['BINDING_SHA']==parameters['binding']['sha256']and globals_ns['MATERIALIZER_SHA']==parameters['materializer']['sha256']and globals_ns['MATERIALIZER_REVIEW_SHA']==parameters['materializer_root_review']['sha256']and (globals_ns['EXPECTED_FILES'],globals_ns['EXPECTED_BYTES'])==(7570,1638318523)and globals_ns['ATTEMPT']==E/'persistent-string-promotion-boundary-preparation-v7'and globals_ns['DEST']==E/'persistent-string-promotion-boundary-bindings-v6')
check('capture unchanged limits and identity checks',(globals_ns['MAX_FILES'],globals_ns['MAX_LEAF'],globals_ns['MAX_TOTAL'])==(8192,256*2**20,2*2**30)and globals_ns['IDENTITY_KEYS']==('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns'))
command=doc(H/'command-template.json');request=doc(H/'root-request-template.json');terminal=doc(H/'terminal-collection-contract.json');oldtemplates=[doc(B/n)for n in ('command-template.json','root-request-template.json','terminal-collection-contract.json')]
check('all concrete templates derived exactly',g['derive_templates'](ref(H/'prepare.py'),parameters,*oldtemplates)==(command,request,terminal))
check('closed9 argv duplicate source hash loader and null request SHA',len(command['argv'])==9 and command['argv'][:5]==oldtemplates[0]['argv'][:5]and len(command['argv'][4].encode())==2394 and hashlib.sha256(command['argv'][4].encode()).hexdigest()=='3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694'and command['argv'][5:]==[str(H/'prepare.py'),checked[str(H/'prepare.py')],checked[str(H/'prepare.py')],None])
check('exact10field request remains unissued without selection-root runtime field',len(request)==10 and set(request)==set(oldtemplates[1])and request['issued_utc']is None and request['runner_root_source_review']=={'path':str(C/'persistent-string-promotion-boundary-preparation-root-source-review-v6.json'),'sha256':None})
check('terminal full strict protocol and per-poll clocks conserved',terminal['poll_fields']==['tool','arguments','tool_result','recorded_utc']and {k:v for k,v in terminal.items()if k not in ('collection_path','outcome_path')}=={k:v for k,v in oldtemplates[2].items()if k not in ('collection_path','outcome_path')})
check('fresh capture request attempt and terminal use V7',command['root_request_path']==str(C/'persistent-string-promotion-boundary-preparation-root-disposition-v7.json')and terminal['collection_path']==str(E/'persistent-string-promotion-boundary-preparation-root-launch-v7/tool-terminal-collection.json')and terminal['outcome_path']==str(globals_ns['ATTEMPT']/'outcome.json'))

asource=read(A/'confirm-preparation.candidate.py','49131a557faecde4d07b9def6ad59e22cb491c07ccc342f3666bdf4dff6aa47f').decode();abase=read(a['BASELINE'],a['BASELINE_SHA']).decode();history=doc(ap['selected_history']['path'],ap['selected_history']['sha256']);contract=doc(a['CONTRACT'],'f283b7bcb1758d04bdf91f05b6483842cce416a0492d85058abd04c99a2b4e0c')
a['validate_metadata'](ap,command,terminal,binding,history,contract)
check('acceptance metadata links exact source templates binding and history',ap['command_template']==ref(H/'command-template.json')and ap['terminal_contract']==ref(H/'terminal-collection-contract.json')and ap['binding']==parameters['binding']and ap['input_count']==7570 and ap['input_bytes']==1638318523 and ap['leader_count']==len(history['leaders'])==467 and ap['control_count']==len(history['control_pids'])==42)
check('seven historical jobs retain six positive sessions and null job',len(history['jobs'])==len(binding['post_disposition_jobs'])==7 and history['jobs']==binding['post_disposition_jobs']and sorted(j['session_id']for j in history['jobs']if j['session_id']is not None)==ap['post_disposition_sessions']==[35992,46479,64642,72360,73700,87689]and sum(j['session_id']is None for j in history['jobs'])==1)
check('all future actual acceptance artifacts remain null',all(ap[k]is None for k in ('actual_root_request','actual_tool_terminal_collection','actual_outcome')))
check('acceptance all4 definition bytes conserved',len(definitions(abase))==4 and definitions(abase)==definitions(asource))
values={
 'persistent-string-promotion-boundary-preparation-root-launch-v6':'persistent-string-promotion-boundary-preparation-root-launch-v7',
 'persistent-string-promotion-boundary-preparation-v6':'persistent-string-promotion-boundary-preparation-v7',
 'persistent-string-promotion-boundary-preparation-source-v5':'persistent-string-promotion-boundary-preparation-source-v6',
 'persistent-string-promotion-boundary-bindings-v5':'persistent-string-promotion-boundary-bindings-v6',
 'persistent-string-promotion-boundary-preparation-root-disposition-v6.json':'persistent-string-promotion-boundary-preparation-root-disposition-v7.json',
 '99354105f8c5216422f5dbc8c95a55bbf45d1979d5723307ee91babf3dd239a8':checked[str(H/'command-template.json')],
 '437f21504fd25679bbfaa22cd379483783585f8ca8ee218d14e290b46fd55ae3':checked[str(H/'terminal-collection-contract.json')],
 'persistent-string-promotion-boundary-selection-v6/boundary-bindings.draft.json':'persistent-string-promotion-boundary-selection-v7-draft/boundary-bindings.draft.json',
 '6dda92aceb32de000ba451828f85c5744c78afa5d6139f29a8d7d01ac59617ad':parameters['binding']['sha256'],
 'persistent-string-promotion-boundary-selection-v6/history-selection.json':'persistent-string-promotion-boundary-selection-v7-draft/history-selection.json',
 '2c49fba2379ecb0fddd16b1152cf7fb6d1b7626cc3b2abba4828363780a7df71':ap['selected_history']['sha256'],
 'persistent-string-promotion-boundary-preparation-acceptance-contract-v6.json':'persistent-string-promotion-boundary-preparation-acceptance-contract-v7.json',
 '9e9adc8f9adab415c1af9b815cd65954ed4ba7e34f3335fe6baa01c1eed7967f':checked[str(a['CONTRACT'])],
 'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v5.json':'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json',4406:7570,1447178310:1638318523,4407:7571,351:467,33:42}
hits={k:0 for k in values};session_hits=[]
class LiteralOnly(ast.NodeTransformer):
 def visit_Constant(self,n):
  if type(n.value)in (str,int)and n.value in values:hits[n.value]+=1;n.value=values[n.value]
  return n
 def visit_List(self,n):
  if all(isinstance(x,ast.Constant)for x in n.elts)and [x.value for x in n.elts]==[35992,46479,72360,87689]:session_hits.append(1);n.elts=[ast.Constant(value=x)for x in [35992,46479,64642,72360,73700,87689]];return n
  return self.generic_visit(n)
expected_ast=LiteralOnly().visit(ast.parse(abase));check('acceptance independently closed exact27 literal AST changes',ast.dump(expected_ast)==ast.dump(ast.parse(asource))and hits=={k:(4 if k in (4406,1447178310)else 2 if k=='persistent-string-promotion-boundary-preparation-root-actual-acceptance-v5.json'else 1)for k in values}and len(session_hits)==1 and sum(hits.values())+len(session_hits)==27)
arender,aconserve=a['generate_source'](abase,ap);check('acceptance final bytes and conservation exact',arender==asource and aconserve==doc(A/'conservation.json'))
post=E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py';read(post,'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3')
check('strict retained terminal validator selection unchanged',"source=read(post,'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3')"in asource and "ns['validate_collection'](adapted,argv,outcome)"in asource and 'untimed'not in asource)
oldcontract=doc(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v6.json','9e9adc8f9adab415c1af9b815cd65954ed4ba7e34f3335fe6baa01c1eed7967f')
check('current V7 acceptance contract only four paths changed',set(contract)==set(oldcontract)and {k for k in contract if contract[k]!=oldcontract[k]}=={'future_record_path','preparation_result_path','history_path','tool_terminal_collection_path'}and contract['future_record_path']==str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json'))

issuer_dir=E/'persistent-string-promotion-boundary-preparation-root-launch-v7';derivation=doc(issuer_dir/'issue-source-derivation.json','9bb44dba75539949b6a983a050c298d5620687ddcf90a937a01e86bc2fab7f4e');issuer_old=read(derivation['baseline']['path'],'06e03eeb96955dd5db6e541c768a6b63519485c4fbc111cb926433e93086a380').decode();issuer_new=read(issuer_dir/'issue-request.py','a332501ea9ea64e1dd33d7c39cc4da104438b991e005bb07f74ef586b3e09954').decode()
replacements=[('boundary-preparation-source-v5','boundary-preparation-source-v6'),('boundary-preparation-root-launch-v6','boundary-preparation-root-launch-v7'),('boundary-preparation-root-source-review-v5.json','boundary-preparation-root-source-review-v6.json'),('boundary-preparation-root-disposition-v6.json','boundary-preparation-root-disposition-v7.json'),('boundary-preparation-v6','boundary-preparation-v7'),('boundary-bindings-v5','boundary-bindings-v6')]
ir=issuer_old
for oldtext,newtext in replacements:assert ir.count(oldtext)==1;ir=ir.replace(oldtext,newtext)
check('inert root issuer exact six path substitutions',ir==issuer_new and derivation['exact_path_replacements']==[list(x)for x in replacements]and derivation['source']==ref(issuer_dir/'issue-request.py')and derivation['root_request_issued']is False)
check('both issuer function bytes preserved',len(definitions(issuer_old))==2 and definitions(issuer_old)==definitions(issuer_new))
check('issuer retains parameterized root hash resource gate and exclusive writes',"p.add_argument('--root-source-review-sha256',required=True)"in issuer_new and "min(mem['MemAvailable'],limit-used)>=11*2**30 and disk>=4*2**30"in issuer_new and "path.open('xb')"in definitions(issuer_new)['save']and "argv[6]==argv[7]==template['source']['sha256']"in issuer_new)

for base,record in [(H,generation),(A,ag)]:
 for value in doc(base/'source-metadata-reads.json'):assert checked[value['path']]==value['sha256']
 check('only explicit finite source metadata read by '+base.name,record['parameters']==ref(base/'PARAMETERS.resolved.json')and all(record[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete')))
 ret=doc(base/'generation-tool-return.json');check('exact source-generation return '+base.name,ret['chunk_id']==('843f56'if base==H else 'debede')and type(ret['exit_code'])is int and ret['exit_code']==0 and 'session_id'not in ret and json.loads(ret['output'])==record)
fret=doc(H/'freeze-tool-return.json','caeab8c126f118fcc9a57433dfbf9aa8c9b9f2f578f2c3c13cfcc6505433a098');fo=json.loads(fret['output']);check('exact author freeze terminal binds candidate',fret['chunk_id']=='008efa'and fret['exit_code']==0 and 'session_id'not in fret and fo['manifest']==ref(H/'manifest.json')and fo['freeze']==ref(H/'freeze.json')and fo['candidate']==ref(C/'persistent-string-promotion-boundary-preparation-source-candidate-v6.json')and fo['source_control_files']==41)
for directory,name,countfield,count,toolname,chunk in [(H,'generator-fictional-results.json','total',51,'generator-fictional-tool-return.json','d404cb'),(A,'source-test-results.json','count',50,'source-tests-tool-collection.json','1f9beb')]:
 d=doc(directory/name);tr=doc(directory/toolname);tr=tr.get('tool_result',tr);check('retained author'+str(count)+' fictional checks',d[countfield]==len(d['cases'])==count and tr['chunk_id']==chunk and tr['exit_code']==0 and 'session_id'not in tr and json.loads(tr['output'])=={k:v for k,v in d.items()if k!='cases'})
dispatch_specs=[(H,'generator-fictional-dispatch.json','d16df0d75c1c8a6e8892c58e07ef2d1e08a564bf0b20e95a4ecdaadfe7f62284','generator-fictional-tool-return.json','test-generator.py',2000,False),(H,'generation-dispatch.json','9ed75c0290b5c1e710c253c60c58f88d5184375d45ec9d6a7ade7aa9a1b523a3','generation-tool-return.json','build-v6.py',5000,True),(A,'generation-dispatch.json','bf68162f1f2abbef07122871142b9eea58c1e413fb0729289eeee0466758c34f','generation-tool-return.json','build-acceptance.py',3500,True),(H,'freeze-dispatch.json','80f11cd7a47c81e16562fd2e10293e0cdf07491e759773b8eac44cfaca88e546','freeze-tool-return.json','freeze-source.py',2500,False)]
for directory,filename,hashvalue,rawfile,script,budget,hasparams in dispatch_specs:
 record=doc(directory/filename,hashvalue);expected_argv=['python','-I','-B',str((directory/script).relative_to(R))]
 if hasparams:expected_argv+=['--parameters-path',str(directory/'PARAMETERS.resolved.json'),'--parameters-sha256',checked[str(directory/'PARAMETERS.resolved.json')]]
 check('exact retained source command and raw return '+str((directory/filename).relative_to(H)),set(record)=={'tool','arguments','tool_result'}and record['tool']=='exec_command'and set(record['arguments'])=={'cmd','workdir','max_output_tokens'}and shlex.split(record['arguments']['cmd'])==expected_argv and record['arguments']['workdir']==str(R)and record['arguments']['max_output_tokens']==budget and record['tool_result']==doc(directory/rawfile))
read(__file__)
result={'schema':'promotion_capture_v6_independent_final_source_checks_v1','reviewer':'gen5_actual_peer_resume','checks':checks,'checks_passed':len(checks),'scaffold_checks_bound_not_rerun':128,'author_checks_bound_not_rerun':101,'checked_files':checked,'source_review_passed':True,'blocking_findings':[],'scope':'Final41-pin source packet and finite selection metadata, exact25 capture definitions/13 globals, exact4 acceptance definitions/27 literals, and inert root issuer2 definitions/6 path literals. Selected input map is parsed as metadata only; its payload paths and root/peer nested checked maps are not followed. No capture, helper, issuer, resource/process reader or production entrypoint runs.','actual_generator_main_called':False,'actual_capture_or_acceptance_or_request_issued':False,'binding_input_payloads_read_or_statted':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
with(O/'final-results.json').open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'checks_passed':len(checks),'scaffold_checks_bound':128,'checked_files':len(checked),'source_review_passed':True,'full_port_complete':False}))
