"""Frozen concrete functions on retained JSON and explicitly fictional payload bytes."""
import ast,copy,datetime,hashlib,json,pathlib,re
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v12';O=E/'persistent-string-promotion-recovery-v12-composition-independent-v1'
checked={};checks=[]
def ck(v,m):
 if not v:raise AssertionError(m)
 checks.append(m)
def read(p,h=None,loader=False):
 p=pathlib.Path(p);ck(p.is_relative_to(C)and p.suffix in ('.json','.py','.txt')and not p.is_symlink(),'bounded metadata/source domain:'+str(p));b=p.read_bytes();ck(len(b)<=16*2**20,'metadata size:'+str(p));d=hashlib.sha256(b).hexdigest()
 if h:ck(d==h,'metadata/source digest:'+str(p))
 checked[str(p)]=d;return b
def reject(label,f):
 try:f()
 except (ValueError,KeyError,TypeError,RuntimeError):ck(True,'rejected:'+label)
 else:raise AssertionError('accepted invalid fixture:'+label)
src=read(H/'recovery_operational_v12.py','552cabb66ce15b6aae177f29bbdc076f5f1829b63d66a2de5614320be85c9fd8');tree=ast.parse(src)
ck(all(isinstance(n,(ast.Import,ast.ImportFrom,ast.Assign,ast.FunctionDef,ast.ClassDef))or isinstance(n,ast.Expr)and isinstance(n.value,ast.Constant)for n in tree.body),'helper top level only inert declarations')
ns={'__name__':'_independent_fictional_v12'};exec(compile(tree,'<frozen V12 declarations, no runtime entrypoint>','exec'),ns)
outer=read(E/'launch-persistent-string-promotion-actual-v12.py','1aee4d3e8ea081d71394db80b5a08da43dd9acf8cb6655990eedb6ee4c70d76d');names={'require','integer','parse_proc_stat','validate_leader'};nodes=[n for n in ast.parse(outer).body if isinstance(n,ast.FunctionDef)and n.name in names];ck(len(nodes)==4,'exact final outer four pure identity predicates');identity={'re':re};exec(compile(ast.Module(body=nodes,type_ignores=[]),'<final pure identity functions>','exec'),identity)
cache={};native=ns['V12_G6_ANCHORS']['receipt'];alias=E/'persistent-string-promotion-generation6-preservation-actual-v1/retained-attempt/receipt.json'
class Memory:
 def __init__(self,mutations=None,denied=None):self.mutations=mutations or {};self.denied=denied or set();self.requests=[]
 def doc(self,d):
  ns['ref'](d);p=d['path'];key=(p,d['sha256'])
  if key not in cache:cache[key]=json.loads(read(alias if d==native else p,d['sha256']))
  value=copy.deepcopy(cache[key])
  if p in self.mutations:self.mutations[p](value)
  self.requests.append(('doc',p,d['sha256']));return value
 def raw(self,d):
  ns['ref'](d);p=d['path']
  if p in self.denied:raise ValueError('fixture omits declared pin:'+p)
  self.requests.append(('raw',p,d['sha256']))
  if d==ns['fixed']('post')or d==ns['V12_G6_ANCHORS']['loader']:return read(p,d['sha256'])
  return b'FICTIONAL_PAYLOAD_BYTES_NOT_RUNTIME_CAPTURE'
legacy={**identity,'RUNNER_SHA':'d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6',
 'v10_provenance':lambda *a:{'before_source':{'path':str(E/'pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v'),'sha256':'5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f'}},
 'v12_prior_pool_provenance':lambda *a:{'before_source':{'path':ns['V11_POOL_CHECKED_BEFORE'],'sha256':ns['V11_POOL_CHECKED_OLD']}},
 'v12_pool_provenance':lambda *a:{'before_source':{'path':ns['V12_POOL_CHECKED_BEFORE'],'sha256':ns['V12_POOL_CHECKED_OLD']},'manifest':ns['V12_G6_ANCHORS']['manifest'],'archive':ns['V12_G6_ANCHORS']['archive']}}
history=Memory().doc(ns['V12_PREFIX_HISTORY']);observed={}
def direct(sid,mem=None,job=None):
 m=mem or Memory();r=ns['v12_direct_diagnostic'](m,copy.deepcopy(ns['V12_DIRECT_SPECS'][sid]['job'])if job is None else job,legacy,history);return r,m
for sid in (42707,46293):
 result,mem=direct(sid);spec=ns['V12_DIRECT_SPECS'][sid];receipt=mem.doc(spec['receipt']);ck(result['leader']==receipt['leader']and result['controls']==spec['controls'],'full final direct function positive:'+str(sid))
 ck(result['began']<=result['ended']<=result['collected'],'available diagnostic chronology:'+str(sid));observed[sid]=mem.requests
 for name,h in receipt['evidence_files'].items():ck(('raw',spec['attempt']+'/'+name,h)in mem.requests,'complete raw evidence requested:'+str(sid)+':'+name)
 changed=copy.deepcopy(spec['job']);changed['session_id']=True;reject('primitive diagnostic sid:'+str(sid),lambda:direct(sid,job=changed))
 rp=spec['receipt']['path'];reject('retained timeout type must remain float:'+str(sid),lambda sid=sid,rp=rp:direct(sid,Memory({rp:lambda x:x['policy'].update(timeout_seconds=300)})))
42707 if False else None
spec=ns['V12_DIRECT_SPECS'][42707];rp=spec['receipt']['path'];rootp=ns['V12_TIMING_ROOT_ACTUAL']['path']
ck(('doc',rootp,ns['V12_TIMING_ROOT_ACTUAL']['sha256'])in observed[42707],'failed branch explicitly consumes exact rootactual5f9')
for name,h in ns['V12_TIMING_RAW_EVIDENCE'].items():
 path=spec['attempt']+'/'+name
 reject('omitted selected raw pin:'+name,lambda path=path:direct(42707,Memory(denied={path})))
 reject('omitted receipt raw entry:'+name,lambda name=name:direct(42707,Memory({rp:lambda x:x['evidence_files'].pop(name)})))
 reject('changed receipt raw hash:'+name,lambda name=name:direct(42707,Memory({rp:lambda x:x['evidence_files'].update({name:'0'*64})})))
 reject('omitted root actual raw pin:'+name,lambda path=path:direct(42707,Memory({rootp:lambda x:x['checked_files'].pop(path)})))
 reject('changed root actual raw hash:'+name,lambda path=path:direct(42707,Memory({rootp:lambda x:x['checked_files'].update({path:'0'*64})})))
for key,value in [('actual_tool_session',46293),('actual_terminal_exit_code',True),('compiler_exit_code',0),('kernel_audit_accepted',True),('resource_samples',2877),('compiled_object_produced',True),('copied_context_unchanged',False)]:
 reject('rootactual rejects '+key,lambda key=key,value=value:direct(42707,Memory({rootp:lambda x:x.update({key:value})})))
reject('unknown extra raw evidence',lambda:direct(42707,Memory({rp:lambda x:x['evidence_files'].update({'extra.json':'0'*64})})))
reject('changed stop signal',lambda:direct(42707,Memory({rp:lambda x:x['stop_action'][0].update(signal=9)})))
reject('changed stopped leader start',lambda:direct(42707,Memory({rp:lambda x:x['stop_action'][0].update(start_ticks=1)})))
for sid in (42707,46293):
 cp=ns['V12_DIRECT_SPECS'][sid]['collection']['path']
 reject('wrong terminal sid:'+str(sid),lambda sid=sid,cp=cp:direct(sid,Memory({cp:lambda x:x.update(session_id=1)})))
 reject('missing terminal poll:'+str(sid),lambda sid=sid,cp=cp:direct(sid,Memory({cp:lambda x:x['collections'].pop()})))
 reject('different terminal stdout:'+str(sid),lambda sid=sid,cp=cp:direct(sid,Memory({cp:lambda x:x['tool_result'].update(output='{}\n')})))
g6mem=Memory();g6job=copy.deepcopy(history['jobs'][8]);coll,out=ns['v12_generation6_collected_pair'](g6mem,g6job,legacy,history)
ck([x['tool_result']['chunk_id']for x in [coll['start'],*coll['collections']]]==['b61bf2','656fe3','27611d'],'complete G6 actual three strict timed returns')
ck(out['receipt_sha256']==native['sha256'],'G6 whole collected_pair genuine retained receipt join')
g6cp=ns['V12_G6_ANCHORS']['collection']['path']
reject('G6 missing poll local timestamp',lambda:ns['v12_generation6_collected_pair'](Memory({g6cp:lambda x:x['collections'][0].pop('recorded_utc')}),g6job,legacy,history))
reject('G6 replay64642 session',lambda:ns['v12_generation6_collected_pair'](Memory({g6cp:lambda x:x.update(session_id=64642)}),g6job,legacy,history))
ck(len(set(p for reqs in observed.values()for _,p,h in reqs))<16384,'direct selected logical paths finite under reviewed count')
# The source-only materializer must fail on each still-null source-review descriptor before Memory.
ms=read(E/'persistent-string-promotion-boundary-builder-source-v7/materialize_boundary.draft.py','86f3205b69b20acaf9192bd951cdb3feacf04a1242c12dd1602597176daa04f7');mt=ast.parse(ms)
selected=[n for n in mt.body if isinstance(n,(ast.Import,ast.ImportFrom,ast.Assign,ast.FunctionDef,ast.ClassDef))];mn={'__name__':'_inert_mat7_declarations'};exec(compile(ast.Module(body=selected,type_ignores=[]),'<MAT7 declarations>','exec'),mn)
def bomb(*a,**k):raise AssertionError('Memory must not be constructed by inert draft')
mn['Memory']=bomb
for first in (True,False):
 if not first:mn['SOURCES']['source_root']=(mn['SOURCES']['source_root'][0],'1'*64)
 reject('MAT pending '+('root'if first else'peer')+' refuses before Memory',lambda:mn['prepare']({},{}))
report={'schema':'promotion_v12_independent_concrete_route_interface_checks_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'passed':True,'checks':checks,'checks_count':len(checks),'checked_files':checked,'logical_payload_requests':{str(k):v for k,v in observed.items()},'g6_logical_payload_requests':g6mem.requests,'selected_final_helper_sha256':'552cabb66ce15b6aae177f29bbdc076f5f1829b63d66a2de5614320be85c9fd8','both_complete_direct_functions_exercised':True,'complete_g6_collected_pair_exercised':True,'failed42707_explicit_root_raw_stop_obligation_verified':True,'historical_provenance_callbacks_are_explicit_mocks':True,'entire_later_history_replay_performed':False,'old_predecessor_authority_replayed':False,'actual_payload_read_or_hashed':False,'runtime_prepare_performed':False,'inert_prepare_early_refusal_only':True,'process_observation_performed':False,'proof_acceptance':False,'full_port_complete':False}
with(O/'route-interface-results.json').open('x')as f:json.dump(report,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'passed':True,'checks':len(checks),'checked_files':len(checked),'results_sha256':hashlib.sha256((O/'route-interface-results.json').read_bytes()).hexdigest()}))
