"""Generated source and exact retained-failure predicates, never operational imports."""
import ast,copy,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=Path(__file__).parent;OLD=E/'persistent-string-promotion-generation6-preservation-source-v1';OR=E/'persistent-string-promotion-generation6-preservation-root-source-v1';checked={};checks=[]
def raw(p,h=None):
 p=Path(p);a=p.lstat();assert p.is_relative_to(C)and p.resolve()==p and stat.S_ISREG(a.st_mode)and a.st_nlink==1 and a.st_size<=16*2**20;b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h;checked[str(p)]=d;return b
def obj(p,h=None):return json.loads(raw(p,h))
def doc(r):return obj(r['path'],r['sha256'])
def check(name,fn,ok=True):
 try:assert fn()is not False
 except(AssertionError,ValueError,KeyError,TypeError):assert not ok,name
 else:assert ok,name
 checks.append({'name':name,'accepted':ok})
g=obj(H/'generation.json');params=obj(H/'PARAMETERS.resolved.json');recipe=doc(g['recipe']);source=raw(g['worker']['path'],g['worker']['sha256']).decode();old=raw(OLD/'worker.py','c084bc4c351a5d40c9636f7d4819e43b936b464b4877ae0b4e8420fe01de9b28').decode();tree=ast.parse(source);ot=ast.parse(old);defs=lambda t:{n.name:n for n in t.body if isinstance(n,ast.FunctionDef)};a,b=defs(ot),defs(tree)
check('exact16 worker definitions',lambda:set(a)==set(b)and len(a)==16)
for n in a:
 if n!='main':check('unchanged worker helper '+n,lambda n=n:ast.get_source_segment(old,a[n])==ast.get_source_segment(source,b[n]))
begin,end='    need(not DEST.exists()',"    report = {'schema':"
check('complete archive/readback/CRC/padding/reinventory block identical',lambda:old[old.index(begin):old.index(end)]==source[source.index(begin):source.index(end)])
check('final inventory/archive hash recheck identical',lambda:"    need(inventory(controls) == before and sha(archive) == archive_sha, 'final preservation anchors changed')"in source)
assign={n.targets[0].id:n for n in tree.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)};pins=ast.literal_eval(assign['PINS'].value.generators[0].iter.func.value);controls=obj(H/'complete-control-pins.json')
check('exact declared pin-map equality',lambda:pins==controls['checked_files_declared_only'])
failed_name='AguaLArenaNameStringPromotionPreparation';failed_sha='a7debe5c5dd6c16bbbd344cb089bb72ce6bd52c17e6045a00dec6a70964f0f4e'
check('SOURCE selects actual failed canonical module',lambda:ast.literal_eval(assign['SOURCE'].value.args[0])==str(R/'rocq'/str(failed_name+'.v')))
for name,h in[(failed_name,failed_sha),('AguaLArenaPoolCopy0','809b35b51e020483aad9ac3974c2cc761ea264c09a866a567f3e13945f9c0617'),('AguaLArenaPoolCopy0Loop','9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6')]:
 check('direct canonical/staged '+name,lambda name=name,h=h:pins[str(R/'rocq'/(name+'.v'))]==pins['/workspace/.proof-native/linux-persistent-string-promotion-v7/'+name+'.v']==h)
extra={recipe[k]['path']:recipe[k]['sha256']for k in('worker','loader')}
check('exact complete runner input union',lambda:recipe['exact_input_sha256']=={**pins,**extra}and len(pins)==g['worker_pin_count']and len(recipe['exact_input_sha256'])==g['runner_input_count'])
argv=recipe['runner_command_argv'];i=argv.index('--input');o=argv.index('--output');z=argv.index('--')
check('every sorted input passed exactly once',lambda:argv[i:o]==[v for p in sorted(recipe['exact_input_sha256'])for v in('--input',p)])
check('exact four output paths passed once',lambda:argv[o:z]==[v for p in recipe['expected_output_paths']for v in('--output',p)]and len(recipe['expected_output_paths'])==4)
check('exact seven-field isolated worker dispatch',lambda:argv[z+1:]==recipe['worker_command_argv']and len(recipe['worker_command_argv'])==7 and recipe['worker_command_argv'][1:4]==['-I','-B','-c'])
check('exact preserved worker loader',lambda:raw(recipe['loader']['path'],recipe['loader']['sha256'])==raw(OLD/'exact-source-dispatch-guard.py.txt','3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694'))
check('same600second2GiB7GiB shared-lock policy',lambda:recipe['policy']=={'lock':'/workspace/.proof-linux/proof.lock','reserve_bytes':7*2**30,'rss_cap_bytes':2*2**30,'sampling_seconds':0.1,'timeout_seconds':600})
check('inert source recipe',lambda:all(recipe[k]is False for k in('ready','actual_job_started','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete')))
check('no future actual anchors invented',lambda:all(recipe[k]is None for k in('actual_fresh_absence','actual_resources','actual_root_activation','actual_terminal_collection','root_source_review','independent_source_review')))
history=doc(recipe['history']);check('exact ordered585plus118 equals703',lambda:len(history['prior_leaders'])==585 and len(history['new_leaders'])==118 and len(history['leaders'])==703 and history['leaders']==history['prior_leaders']+history['new_leaders'])
check('exact59plus5 equals64 controls',lambda:len(history['prior_controls'])==59 and history['new_controls']==[166343,166345,166346,166347,166363]and history['required_absent_pids']==sorted(set(history['prior_controls'])|set(history['new_controls']))and len(history['required_absent_pids'])==64)
check('same source admission bounds',lambda:recipe['future_root_admission']['minimum_effective_headroom_bytes']==9*2**30 and recipe['future_root_admission']['minimum_disk_free_bytes']==2*2**30 and recipe['future_root_admission']['fresh_complete_leader_scan_count']==703)
check('exact declared receipt/input/raw counts',lambda:(controls['declared_command_input_count'],controls['declared_raw_evidence_count'],controls['declared_receipt_count'])==(956,589,118))
check('source-only finite reads',lambda:controls['native_payload_bytes_opened_or_hashed']is False and all(Path(p).is_relative_to(C)for p in controls['source_and_retained_metadata_read']))
root=doc(params['root_failure_disposition']);receipt=doc(root['retained_copies'][params['failed_receipt_declared']['path']]);result=doc(root['retained_copies'][params['failed_result_declared']['path']]);calls=[n for n in ast.walk(b['main'])if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='need']
def expr(label):return next(n.args[0]for n in calls if any(isinstance(x,ast.Constant)and x.value==label for x in n.args))
terminal=expr('wrong terminal generation');facts=expr('exact retained compiler failure differs')
def pred(e,r,log=receipt['evidence_files']['command.log']):return eval(compile(ast.Expression(e),'<retained-source-predicate>','eval'),{'receipt':r,'result':result,'FAILED':Path('/fictional/receipt.json'),'sha':lambda p:log})
check('actual command_failed exit1 accepted',lambda:pred(terminal,receipt));check('actual syntax failure and missing stop-action accepted',lambda:pred(facts,receipt));check('root null records actual absent receipt key',lambda:'stop_action'not in receipt and root['stop_action']is None)
for name,key,value,e in [('resource stop is not this failure','status','resource_stopped',terminal),('minus15 is not compiler exit1','exit_code',-15,terminal),('rounded elapsed refused','elapsed_seconds',0.643,facts),('invented empty stop action refused','stop_action',[],facts),('invented null stop action refused','stop_action',None,facts),('wrong runtime failure refused','failure','RuntimeError: wall time cap',facts)]:
 r=copy.deepcopy(receipt);r[key]=value;check(name,lambda r=r,e=e:pred(e,r),False)
for name,key,value in [('changed timeout','timeout_seconds',600),('changed RSS cap','rss_cap_bytes',2*2**30),('changed reserve','reserve_bytes',0)]:
 r=copy.deepcopy(receipt);r['policy'][key]=value;check(name+' refused',lambda r=r:pred(facts,r),False)
check('changed retained diagnostic log refused',lambda:pred(facts,receipt,'0'*64),False)
launcher=raw(g['launcher']['path'],g['launcher']['sha256']).decode();oldlauncher=raw(OR/'launch.py','9c7dc30503b2294c900311c09adae3b6e265e5482366f98ef24536bdea11849d').decode();la,lb=defs(ast.parse(oldlauncher)),defs(ast.parse(launcher));check('same8 launcher definitions',lambda:set(la)==set(lb)and len(la)==8)
for n in la:
 if n!='main':check('unchanged launcher helper '+n,lambda n=n:ast.get_source_segment(oldlauncher,la[n])==ast.get_source_segment(launcher,lb[n]))
template=doc(g['root_command_template']);oldtemplate=obj(OR/'command-template.json','622cc4058f5355dd5b8b78c948b1cc53b4c0366ec7fb554c48aa49f9b0e71edf')
check('same exact root loader',lambda:template['argv'][:5]==oldtemplate['argv'][:5]);check('new launcher source with unresolved actual root review',lambda:len(template['argv'])==9 and template['argv'][5:7]==[g['launcher']['path'],g['launcher']['sha256']]and template['argv'][-1]is None)
check('no actual job or payload performed',lambda:g['actual_worker_or_archive_executed']is False and g['native_payload_bytes_opened_or_hashed']is False and g['proof_acceptance']is g['full_port_complete']is False)
report={'schema':'persistent_string_promotion_generation7_preservation_source_checks_v1','checks_passed':len(checks),'checks':checks,'checked_source_and_retained_metadata':checked,'runtime_payload_map_dereferenced':False,'worker_or_launcher_executed':False,'archive_or_inventory_created':False,'proof_acceptance':False,'full_port_complete':False}
with(H/'source-test-results.json').open('xb')as f:f.write((json.dumps(report,sort_keys=True,indent=2)+'\n').encode())
print(json.dumps({k:v for k,v in report.items()if k not in('checks','checked_source_and_retained_metadata')},sort_keys=True))
