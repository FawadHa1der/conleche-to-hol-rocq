from pathlib import Path,PurePosixPath
from types import SimpleNamespace
import ast,copy,hashlib,json
E=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence');H=E/'persistent-string-promotion-final-boundary-review-source-v3';OLD=E/'persistent-string-promotion-final-boundary-review-source-v2'
checks=[]
def check(name,v):
 assert v,name
 checks.append(name)
expected={'review.py':'119cc32ffd653b94b94ee329caedcff01f34f5e2eedff4514a690d9e45a84177','command-template.json':'f49d25be030981982a98265c47107474c3cf8e6001ebb02a122486aea3938f31','capsule-template.json':'b4a2227fabfcaaa901a1daff503a9d010cfb2cdfd312b2ed64b9e9ee2664bbf0','terminal-collection-contract.json':'0e9e9f549f669518378c22a8852c9abe5bdf4e5d034221c0bcd37b9330f09be0'}
raws={};pins={}
for n,h in expected.items():
 raw=(H/n).read_bytes();check('exact source pin '+n,hashlib.sha256(raw).hexdigest()==h);raws[n]=raw;pins[str(H/n)]=h
old=(OLD/'review.py').read_bytes();check('exact predecessor source pin',hashlib.sha256(old).hexdigest()=='af9593df5b1547000274bf5c8b481048f6bb320c33153d78691761b616ee3f1b');pins[str(OLD/'review.py')]=hashlib.sha256(old).hexdigest()
old_docs={}
for n in ('command-template.json','capsule-template.json','terminal-collection-contract.json'):
 raw=(OLD/n).read_bytes();old_docs[n]=json.loads(raw);pins[str(OLD/n)]=hashlib.sha256(raw).hexdigest()
source=raws['review.py'];tree=ast.parse(source);oldtree=ast.parse(old)
def defs(t):return {n.name:ast.dump(n,include_attributes=False)for n in t.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
check('all22 definitions unchanged',defs(tree)==defs(oldtree)and len(defs(tree))==22)
ns={'Path':PurePosixPath,'json':json}
functions={'need','exact','ref','envelope','capsule_pins','actual_collection'}
nodes=[n for n in tree.body if isinstance(n,ast.Assign)or isinstance(n,ast.FunctionDef)and n.name in functions]
exec(compile(ast.Module(body=nodes,type_ignores=[]),'<source constants and pure checks only>','exec'),ns)
command=json.loads(raws['command-template.json']);capsule=json.loads(raws['capsule-template.json']);terminal=json.loads(raws['terminal-collection-contract.json'])
oldcmd=old_docs['command-template.json'];oldcap=old_docs['capsule-template.json'];oldterm=old_docs['terminal-collection-contract.json']
check('exact9 argv and sole final null',len(command['argv'])==9 and [i for i,x in enumerate(command['argv'])if x is None]==[8])
check('literal loader/prefix unchanged',command['argv'][:5]==oldcmd['argv'][:5])
check('source path and duplicated hash exact',command['argv'][5:8]==[str(H/'review.py'),expected['review.py'],expected['review.py']])
check('command field migration only argv and capsule path',{k:v for k,v in command.items()if k not in ('argv','capsule_path')}=={k:v for k,v in oldcmd.items()if k not in ('argv','capsule_path')})
check('capsule path matches source',command['capsule_path']==str(ns['CAPSULE']))
check('command authority remains inert',all(command[k]is False for k in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'))and all(command[k]is None for k in ('actual_command_request','actual_root_capsule','actual_tool_terminal_collection')))
loader=ast.parse(command['argv'][4]);rewrite=next(n for n in loader.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Attribute)and isinstance(t.value,ast.Name)and t.value.id=='sys'and t.attr=='argv'for t in n.targets))
for request in ('a'*64,'b'*64):
 args=command['argv'][5:];args[-1]=request;fake=SimpleNamespace(argv=['-c',*args]);local={'sys':fake,'p':args[0]}
 exec(compile(ast.Module(body=[rewrite],type_ignores=[]),'<loader argv routing only>','exec'),local)
 check('loader source/capsule hash route '+request[0],fake.argv==[str(H/'review.py'),expected['review.py'],request])
check('main exact three argument contract',"need(len(sys.argv)==3,'source SHA and root capsule SHA required')"in source.decode())
check('capsule exact20 protocol fields',len(capsule)==20 and set(capsule)==set(ns['CAPSULE_FIELDS'].split())and set(capsule)==set(oldcap))
check('capsule scalar fields unchanged',{k:v for k,v in capsule.items()if not isinstance(v,dict)}=={k:v for k,v in oldcap.items()if not isinstance(v,dict)})
check('capsule inert claims and empty input map',all(capsule[k]is False for k in ('all_relevant_controls_listed','no_intervening_command_jobs','actual_review_authorized','proof_acceptance','full_port_complete'))and capsule['recorded_utc']is None and capsule['input_refs']=={})
check('capsule source pin exact',capsule['source']=={'path':str(H/'review.py'),'sha256':expected['review.py']})
check('capsule binding alone has fixed input digest',capsule['original_binding']['sha256']=='6dda92aceb32de000ba451828f85c5744c78afa5d6139f29a8d7d01ac59617ad'and all(v['sha256']is None for k,v in capsule.items()if isinstance(v,dict)and k not in ('source','original_binding','input_refs')))
check('capsule source review label exact',capsule['root_source_review']['path']==str(ns['ROOT_REVIEW']))
check('terminal contract only path migration',{k:v for k,v in terminal.items()if k not in ('collection_path','outcome_path')}=={k:v for k,v in oldterm.items()if k not in ('collection_path','outcome_path')})
check('full11 collection fields retained',len(terminal['collection_fields'])==11 and set(terminal['collection_fields'])==set('schema recorded_utc session_id tool arguments tool_result start collections direct_tool_terminal_collected proof_acceptance full_port_complete'.split()))
check('full start and poll return fields',set(terminal['start_fields'])=={'tool','arguments','tool_result'}and set(terminal['poll_fields'])=={'tool','arguments','tool_result','recorded_utc'})
check('all-return and synchronous contract retained',terminal['all_start_poll_terminal_returns_required']is True and terminal['synchronous_terminal_without_session_or_polls_supported']is True and type(terminal['terminal_exit_code_required'])is int and terminal['terminal_exit_code_required']==0)
check('outcome path matches source',terminal['outcome_path']==str(ns['OUT']/'outcome.json'))
main=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='main');outcome_node=next(n for n in main.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='outcome'for t in n.targets))
check('successful outcome exact19 source fields',len(terminal['successful_outcome_fields'])==19 and {k.value for k in outcome_node.value.keys}==set(terminal['successful_outcome_fields']))
check('successful files exact four source roles',set(terminal['successful_file_keys'])=={'resources','physical_capture','review_result','independent_review'})
check('compact finite sorted stdout contract',ns['envelope']({'z':1,'a':False})==b'{"a":false,"z":1}\n')
try:ns['envelope']({'x':float('nan')})
except ValueError:checks.append('nonfinite stdout refused')
else:raise AssertionError('nonfinite stdout accepted')
calls=[]
value={'schema':'fictional_collection','start':{'exact':'retained'},'collections':[{'poll':'retained'}]};original=copy.deepcopy(value);outcome={'fictional':True}
ns['actual_collection'](value,'fictional_collection',command,'c'*64,outcome,{'validate_collection':lambda v,a,o:calls.append((v,a,o))})
check('schema-only adapter preserves original records',value==original and calls[0][0]=={**value,'schema':'hol_remaining100_completed_audit_actual_tool_terminal_collection_v1'})
check('adapter expected argv comes only from template',calls[0][1]==command['argv'][:-1]+['c'*64]and calls[0][2]is outcome and command['argv'][-1]is None)
for name,t in [('wrong arity',{**command,'argv':command['argv'][:-1]}),('prepopulated final arg',{**command,'argv':command['argv'][:-1]+['d'*64]})]:
 try:ns['actual_collection'](value,'fictional_collection',t,'c'*64,outcome,{'validate_collection':lambda *x:None})
 except ValueError:checks.append('adapter '+name+' refused')
 else:raise AssertionError(name)
try:ns['actual_collection'](value,'wrong_schema',command,'c'*64,outcome,{'validate_collection':lambda *x:None})
except ValueError:checks.append('adapter wrong collection schema refused')
else:raise AssertionError('wrong schema')
def utc(value):
 if type(value)is not str:raise ValueError('fictional utc rejects null')
mods={'builder':{'utc':utc,'false':lambda value:None}}
try:ns['capsule_pins'](capsule,'c'*64,expected['review.py'],mods)
except ValueError:checks.append('inert capsule refused before map use')
else:raise AssertionError('inert capsule')
print(json.dumps({'checks':checks,'source_only_checks':len(checks),'checked_source_files':pins,'template_migration_clear':True,'actual_records_maps_dereferenced':False,'main_fullprepare_capture_or_runtime_executed':False,'report_files_written':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
