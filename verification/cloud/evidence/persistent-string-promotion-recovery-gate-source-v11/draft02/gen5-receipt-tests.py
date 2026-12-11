"""Owned in-memory receipt/provenance models; no real runtime map execution."""
import ast,copy,hashlib,json,re
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');H=Path(__file__).parent;E=R/'verification/cloud/evidence'
checked={};checks=[]
def read(p,h=None):
 b=Path(p).read_bytes();s=hashlib.sha256(b).hexdigest();assert h is None or h==s;checked[str(p)]=s;return b
ns={'__name__':'fictional_gen5_receipt'}
exec(compile(read(H.parent/'draft01/recovery_operational_v11.draft.py','c2d018e89fbf7bb29f4e1789ad5ab3cfaf8a2aadf59c1349a6b8c51179721d42'),'<pure helper definitions>','exec'),ns)
exec(compile(read(H/'generation5_route.py'),'<new route definitions>','exec'),ns)
a=ns['V11_G5_ANCHORS'];root=ns['ROOT'];outer=ns['V11_G5_OUTER'];sha='c'*64;loader='fictional loader'
argv=[ns['PYTHON'],'-I','-B','-c',loader,a['launcher']['path'],a['launcher']['sha256'],a['root_source']['path'],a['root_source']['sha256']]
worker=[ns['PYTHON'],'-I','-B','-c',loader,a['worker']['path'],a['worker']['sha256']]
policy={'lock':'/workspace/.proof-linux/proof.lock','reserve_bytes':7*2**30,'rss_cap_bytes':2*2**30,'sampling_seconds':0.1,'timeout_seconds':600}
receipt_policy={k:v for k,v in policy.items()if k!='lock'};receipt_policy.update(admission='headroom >= RSS cap + reserve',live='headroom >= reserve; summed process-group RSS <= cap',warning='sampling is not an allocation reservation or hard cgroup limit')
pool=root+'/rocq/AguaLArenaPoolCopy0.v';loop=root+'/rocq/AguaLArenaPoolCopy0Loop.v'
prechecked={a['root_source']['path']:a['root_source']['sha256'],a['launcher']['path']:a['launcher']['sha256'],pool:ns['V11_POOL_CHECKED_OLD'],loop:'9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6'}
prechecked.update({f'/fictional/input/{i:04d}':sha for i in range(2543)})
assert len(prechecked)==2547
exact_inputs=dict(list(prechecked.items())[:2482])
receipt_inputs=dict(prechecked);receipt_inputs.update({a['launch_start']['path']:a['launch_start']['sha256'],a['preflight']['path']:a['preflight']['sha256'],outer+'/group-absence.json':sha});assert len(receipt_inputs)==2550
outputs=[str(E/'persistent-string-promotion-failure-v5'/n)for n in ('inventory-before.json','inventory-after.json','whole-failed-generation.tar.gz','archive-manifest.json')]
output_hashes={outputs[0]:sha,outputs[1]:sha,outputs[2]:a['archive']['sha256'],outputs[3]:a['manifest']['sha256']}
recipe={'schema':'persistent_string_promotion_generation5_preservation_source_recipe_v1','cwd':root,'python':{'path':ns['PYTHON'],'sha256':ns['PYTHON_SHA']},'worker':a['worker'],'loader':a['loader'],'runner':{'path':root+'/verification/cloud/linux_job.py','sha256':'d'*64},'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False,'worker_command_argv':worker,'policy':policy,'job_evidence_root':ns['V11_G5_EVIDENCE_ROOT'],'expected_output_paths':outputs,'exact_input_sha256':exact_inputs}
receipt={'command':worker,'cwd':root,'runner_sha256':'d'*64,'executable':recipe['python'],'exit_code':0,'failure':None,'status':'command_passed_not_proof_accepted','proof_acceptance':False,'full_port_complete':False,'policy':receipt_policy,'expected_outputs':outputs,'outputs':output_hashes,'inputs':receipt_inputs}
preflight={'schema':'promotion_generation5_preservation_preflight_v1','root_serial_slot_assigned':True,'command_argv':worker,'policy':policy,'checked_inputs':prechecked,'proof_acceptance':False,'full_port_complete':False}
manifest={'inventory_before_sha256':sha,'inventory_after_sha256':sha}
start={'schema':'promotion_generation5_preservation_start_v1','root_review_sha256':a['root_source']['sha256']}
docs={a['recipe']['path']:recipe,a['receipt']['path']:receipt,a['preflight']['path']:preflight,a['manifest']['path']:manifest,a['launch_start']['path']:start}
parser_source=read(E/'launch-persistent-string-promotion-actual-v6.py','15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42')
parser_node=next(n for n in ast.parse(parser_source).body if isinstance(n,ast.FunctionDef)and n.name=='parse_proc_stat')
parser_ns={'re':re,'require':ns['need'],'integer':lambda v,label,positive=False:ns['nat'](v,label,positive)}
exec(compile(ast.Module(body=[parser_node],type_ignores=[]),'<unchanged pure raw stat parser>','exec'),parser_ns)
chain=[]
for pid,pgrp,ppid,tick,state in [(109916,109915,109915,4104592,'R'),(109915,109915,109914,4104592,'S'),(109914,109914,109912,4104592,'S'),(109912,109912,599,4104590,'S'),(599,599,0,1908,'S')]:
 fields=['0']*50;fields[0]=state;fields[1]=str(ppid);fields[2]=str(pgrp);fields[3]=str(pgrp);fields[19]=str(tick)
 chain.append({'pid':pid,'pgrp':pgrp,'ppid':ppid,'start_ticks':tick,'state':state,'raw_stat':str(pid)+' (fictional) '+' '.join(fields)+'\n'})
preflight['launcher_observed_ancestry']=chain
receipt['leader']={'pid':109919,'pgrp':109919,'ppid':109916,'start_ticks':4104705,'rss_bytes':0,'state':'R'}
docs[a['root_actual']['path']]={'new_control_rows':copy.deepcopy(chain[:-1]),'new_worker_leader':dict(receipt['leader'])}
outcome={'command_argv':worker,'attempt':ns['V11_G5_ATTEMPT'],'receipt_sha256':a['receipt']['sha256'],'runner_status':'command_passed_not_proof_accepted','status':'command_passed_not_proof_accepted','usable_as_origin':False}
job={'actual_command_count':1,'all_command_receipts_listed':True,'receipt_refs':[a['receipt']],'launch_start':a['launch_start'],'control_pids':[109912,109914,109915,109916]}
provenance={'manifest':a['manifest'],'archive':a['archive'],'before_source':{'path':ns['V11_POOL_CHECKED_BEFORE'],'sha256':ns['V11_POOL_CHECKED_OLD']}}
class Memory:
 def __init__(self,documents):self.documents=documents;self.reads=[]
 def doc(self,value):self.reads.append(('doc',dict(value)));return copy.deepcopy(self.documents[value['path']])
 def raw(self,value):self.reads.append(('raw',dict(value)));return loader.encode() if value['path']==a['loader']['path'] else b'fictional bytes'
legacy={'RUNNER_SHA':'d'*64,'v11_pool_provenance':lambda inputs,history:copy.deepcopy(provenance),'parse_proc_stat':parser_ns['parse_proc_stat']}
mem=Memory(docs);ns['v11_generation5_preservation_receipt'](mem,job,outcome,argv,legacy,{})
checks.append('fictional complete2550 input union and fixed outputs pass')
reads=[v for k,v in mem.reads if k=='raw']
assert {'path':ns['V11_POOL_CHECKED_BEFORE'],'sha256':ns['V11_POOL_CHECKED_OLD']}in reads and not any(v['path']==pool for v in reads)
checks.append('historical canonical Pool routes only to retained-before bytes')
assert {'path':loop,'sha256':prechecked[loop]}in reads
checks.append('current canonical Loop9b remains physical')
def reject(name,change):
 d,j,o,l=copy.deepcopy(docs),copy.deepcopy(job),copy.deepcopy(outcome),dict(legacy);change(d,j,o,l)
 try:ns['v11_generation5_preservation_receipt'](Memory(d),j,o,argv,l,{})
 except (ValueError,KeyError,TypeError):checks.append(name)
 else:raise AssertionError(name)
reject('reject generation4 recipe schema',lambda d,j,o,l:d[a['recipe']['path']].update(schema='persistent_string_promotion_generation4_preservation_source_recipe_v1'))
reject('reject changed worker identity',lambda d,j,o,l:d[a['recipe']['path']]['worker'].update(sha256='e'*64))
reject('reject changed resource timeout',lambda d,j,o,l:d[a['recipe']['path']]['policy'].update(timeout_seconds=1200))
reject('reject changed actual resource RSS',lambda d,j,o,l:d[a['receipt']['path']]['policy'].update(rss_cap_bytes=4*2**30))
reject('reject changed actual runner',lambda d,j,o,l:d[a['receipt']['path']].update(runner_sha256='e'*64))
reject('reject changed actual executable',lambda d,j,o,l:d[a['receipt']['path']]['executable'].update(sha256='e'*64))
reject('reject changed expected output generation',lambda d,j,o,l:d[a['receipt']['path']]['expected_outputs'].__setitem__(0,'/fictional/failure-v4/inventory-before.json'))
reject('reject omitted output hash',lambda d,j,o,l:d[a['receipt']['path']]['outputs'].pop(outputs[2]))
reject('reject changed archive output hash',lambda d,j,o,l:d[a['receipt']['path']]['outputs'].__setitem__(outputs[2],'e'*64))
reject('reject changed inventory output hash',lambda d,j,o,l:d[a['receipt']['path']]['outputs'].__setitem__(outputs[0],'e'*64))
reject('reject omitted actual runner input',lambda d,j,o,l:d[a['receipt']['path']]['inputs'].pop('/fictional/input/0000'))
reject('reject extra actual runner input',lambda d,j,o,l:d[a['receipt']['path']]['inputs'].__setitem__('/fictional/extra','e'*64))
reject('reject conflicting declared input component',lambda d,j,o,l:d[a['recipe']['path']]['exact_input_sha256'].__setitem__('/fictional/input/0000','e'*64))
reject('reject incomplete preflight input map',lambda d,j,o,l:d[a['preflight']['path']]['checked_inputs'].pop('/fictional/input/0001'))
reject('reject wrong receipt descriptor',lambda d,j,o,l:j['receipt_refs'][0].update(sha256='e'*64))
reject('reject duplicate receipt vector',lambda d,j,o,l:j['receipt_refs'].append(copy.deepcopy(j['receipt_refs'][0])))
reject('reject boolean command count',lambda d,j,o,l:j.update(actual_command_count=True))
reject('reject all receipts flag false',lambda d,j,o,l:j.update(all_command_receipts_listed=False))
reject('reject changed attempt',lambda d,j,o,l:o.update(attempt='/fictional/attempt'))
reject('reject outer receipt hash mismatch',lambda d,j,o,l:o.update(receipt_sha256='e'*64))
reject('reject stopped preservation receipt',lambda d,j,o,l:d[a['receipt']['path']].update(exit_code=-15,status='resource_stopped'))
reject('reject false success flag',lambda d,j,o,l:d[a['receipt']['path']].update(exit_code=True))
reject('reject successful receipt with failure',lambda d,j,o,l:d[a['receipt']['path']].update(failure='unexpected'))
reject('reject proof acceptance',lambda d,j,o,l:d[a['receipt']['path']].update(proof_acceptance=True))
reject('reject changed preflight serial-slot flag',lambda d,j,o,l:d[a['preflight']['path']].update(root_serial_slot_assigned=False))
reject('reject changed launch-start root',lambda d,j,o,l:d[a['launch_start']['path']].update(root_review_sha256='e'*64))
reject('reject wrong generation provenance',lambda d,j,o,l:l.update(v11_pool_provenance=lambda inputs,history:{'manifest':{'path':'/fictional/v4','sha256':'e'*64},'archive':a['archive']}))
reject('reject missing actual ancestor control',lambda d,j,o,l:j['control_pids'].remove(109912))
reject('reject added shared599 control',lambda d,j,o,l:j['control_pids'].insert(0,599))
reject('reject omitted raw ancestry row',lambda d,j,o,l:d[a['preflight']['path']]['launcher_observed_ancestry'].pop())
reject('reject changed raw ancestry parent',lambda d,j,o,l:d[a['preflight']['path']]['launcher_observed_ancestry'][0].update(raw_stat=d[a['preflight']['path']]['launcher_observed_ancestry'][0]['raw_stat'].replace('R 109915','R 109914',1)))
reject('reject root ancestry mismatch',lambda d,j,o,l:d[a['root_actual']['path']]['new_control_rows'].pop())
reject('reject changed worker parent',lambda d,j,o,l:d[a['receipt']['path']]['leader'].update(ppid=109915))
read(Path(__file__))
result={'schema':'v11_generation5_receipt_fictional_source_checks_v1','check_count':len(checks),'checks':checks,'checked_source_files':checked,'scope':'In-memory descriptor/recipe/receipt models with2550 fictional input declarations. The actual route was not run against real input maps and no archive, native tree, executable, process or proof was accessed.','actual_generation5_route_executed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'gen5-receipt-test-results-v2.json'
with p.open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'check_count':len(checks),'result':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'proof_acceptance':False,'full_port_complete':False}))
