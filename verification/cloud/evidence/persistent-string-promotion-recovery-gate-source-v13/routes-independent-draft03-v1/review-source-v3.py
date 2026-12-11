from pathlib import Path
import ast,copy,datetime,hashlib,json,math,re,shlex,stat
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v13/routes';O=H.parent/'routes-independent-draft03-v1';checks=[];checked={};raws={};docs={}
def ck(label,value):
 if not value:raise AssertionError(label)
 checks.append(label)
def read(p,h):
 p=Path(p);st=p.lstat();assert p.is_relative_to(C)and p.resolve()==p and stat.S_ISREG(st.st_mode)and st.st_size<=16*2**20 and p.suffix in {'.py','.json','.txt','.md'}
 b=p.read_bytes();ck('finite source JSON pin '+str(p),hashlib.sha256(b).hexdigest()==h);checked[str(p)]=h;raws[str(p)]=b
 if p.suffix=='.json':docs[str(p)]=json.loads(b)
 return b
def refuse(label,fn):
 try:fn()
 except (ValueError,KeyError,TypeError):checks.append(label);return
 raise AssertionError('unexpected acceptance '+label)
read(H/'source-manifest.json','47fc092e13af8b83035bd03089c2f45896e5e2271a15aa806df53ccfd105544c');read(H/'source-freeze.json','0cbb1f4da058137a60a483b8f0c1102fe79d1ba91220428c2866fcee0b797ff1');manifest=docs[str(H/'source-manifest.json')];freeze=docs[str(H/'source-freeze.json')]
ck('closed178 metadata files',len(manifest['files'])==freeze['file_count']==178)
for p,h in manifest['files'].items():read(p,h)
p=H/'recovery_operational_v13.draft03.py';s=raws[str(p)].decode();tree=ast.parse(s);old=raws[str(E/'persistent-string-promotion-recovery-gate-source-v12/recovery_operational_v12.py')].decode()
def defs(text):return {n.name:ast.get_source_segment(text,n)for n in ast.parse(text).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
a,b=defs(old),defs(s);ck('exact3 changed existing definitions',{k for k in a if a[k]!=b.get(k)}=={'v10_historical_checked_map','later_history','validate'})
ck('no prior definitions removed',set(a)<=set(b));ck('exact11 new definitions',len(set(b)-set(a))==11)
ck('unchanged Inputs cap slice',hashlib.sha256(b['Inputs'].encode()).hexdigest()=='33c911be02b81f3fddd44e2e378bdeb5d30ad7778895519ce99a401b48804f23')
ck('all previous stopped and direct routes unchanged',all(a[n]==b[n]for n in a if n.startswith(('v11_','v12_'))))
def assigns(text):return {n.targets[0].id:ast.dump(n,include_attributes=False)for n in ast.parse(text).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
x,y=assigns(old),assigns(s);ck('all previous globals unchanged',all(y.get(k)==v for k,v in x.items()))
ns={'ast':ast,'copy':copy,'datetime':datetime,'hashlib':hashlib,'json':json,'math':math,'re':re,'shlex':shlex,'Path':Path}
def constant(node):
 if isinstance(node,ast.Constant):return node.value
 if isinstance(node,ast.Name):return ns[node.id]
 if isinstance(node,ast.Dict):return {constant(k):constant(v)for k,v in zip(node.keys,node.values)}
 if isinstance(node,(ast.List,ast.Tuple,ast.Set)):
  xs=[constant(n)for n in node.elts];return xs if isinstance(node,ast.List)else tuple(xs)if isinstance(node,ast.Tuple)else set(xs)
 if isinstance(node,ast.BinOp)and isinstance(node.op,ast.Add):return constant(node.left)+constant(node.right)
 if isinstance(node,ast.UnaryOp)and isinstance(node.op,ast.USub):return -constant(node.operand)
 if isinstance(node,ast.Call)and not node.keywords and isinstance(node.func,ast.Attribute)and node.func.attr=='split'and not node.args and isinstance(node.func.value,ast.Constant)and type(node.func.value.value)is str:return node.func.value.value.split()
 if isinstance(node,ast.Call)and not node.keywords and isinstance(node.func,ast.Name)and node.func.id=='set'and len(node.args)==1:return set(constant(node.args[0]))
 raise AssertionError('nonliteral top-level assignment '+ast.dump(node))
for n in tree.body:
 if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name):ns[n.targets[0].id]=constant(n.value)
names={'need','exact','nat','utc','same','ref','flags','v11_history_require_activation','v12_history_require_activation','v13_history_require_activation','v13_history_scope','v13_receipt_exit','v13_exact_all_token_quote','v13_generation7_job','v13_generation7_controls','v13_generation7_collection_validator'}
selected=[n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name in names];ck('exact selected pure route functions',len(selected)==len(names))
exec(compile(ast.Module(body=selected,type_ignores=[]),'<independent-selected-route-functions>','exec'),ns)
# All physical source/JSON reads above stay in C. Native receipt names below map only to retained JSON copies.
aliases={}
evidence=docs[ns['V13_FAILED_RECEIPT_METADATA']['path']]
for row in evidence['rows']:
 native=row['receipt'];retained=row['retained_receipt'];ck('retained failed-job receipt metadata exact hash',native['sha256']==retained['sha256']==checked[retained['path']]);aliases[native['path']]=(native['sha256'],docs[retained['path']])
archive_receipt_path=str(E/'persistent-string-promotion-generation7-preservation-actual-v1/retained-attempt/receipt.json');archive_ref=ns['V13_G7_ANCHORS']['receipt'];ck('retained archive receipt exact hash',checked[archive_receipt_path]==archive_ref['sha256']);aliases[archive_ref['path']]=(archive_ref['sha256'],docs[archive_receipt_path])
class InputsMetadata:
 def __init__(self,overrides=None):self.overrides=overrides or {}
 def doc(self,value):
  value=ns['ref'](value);p,h=value['path'],value['sha256']
  if p in aliases:expected,record=aliases[p]
  else:expected,record=checked.get(p),docs.get(p)
  ns['need'](expected==h and record is not None,'closed retained JSON fixture descriptor');return copy.deepcopy(self.overrides.get(p,record))
inputs=InputsMetadata();prefix=inputs.doc(ns['V13_PREFIX_HISTORY']);vectors=inputs.doc(ns['V13_PREFIX_VECTORS']);ctx={'leaders':vectors['leaders'][:234]}
ns['v13_history_require_activation']();checks.append('closed concrete history static binding shape')
ns['v13_history_scope'](inputs,prefix,ctx);checks.append('exact13job membership and704/68 vectors from retained incomplete source prefix')
ck('source prefix still cannot be runtime root history',prefix['issuer']=='source_candidate'and prefix['all_jobs_since_disposition_listed']is False and "history['issuer']=='root'"in b['later_history']and 'persistent_string_promotion_post_disposition_history_v13'in b['later_history'])
for label,change in [('missing13thjob',lambda d:d['jobs'].pop()),('lost true null session',lambda d:d['jobs'][3].update(session_id=999)),('omitted control',lambda d:d['all_known_control_pids'].pop()),('replayed old proof session',lambda d:d['jobs'][-2].update(session_id=70628))]:
 bad=copy.deepcopy(prefix);change(bad);refuse('scope rejects '+label,lambda bad=bad:ns['v13_history_scope'](inputs,bad,ctx))
failed_job=prefix['jobs'][-2];pres_job=prefix['jobs'][-1];count0=count1=0
for ref in failed_job['receipt_refs']:
 receipt=inputs.doc(ref);code=ns['v13_receipt_exit'](inputs,failed_job,ref,receipt);count0+=code==0;count1+=code==1
ck('all118 actual retained receipts obey primitive117zero plus1failure',count0==117 and count1==1)
fref=ns['V13_FAILED_RECEIPT'];failure=inputs.doc(fref)
for label,changes in [('negative15',{'exit_code':-15}),('boolean exit',{'exit_code':True}),('invented stop',{'stop_action':[]}),('resource stopped',{'status':'resource_stopped'}),('replayed successful receipt',{'exit_code':0})]:
 bad={**failure,**changes};refuse('failed receipt rejects '+label,lambda bad=bad:ns['v13_receipt_exit'](inputs,failed_job,fref,bad))
other=next(d for d in failed_job['receipt_refs']if d!=fref);good=inputs.doc(other);bad={**good,'exit_code':1,'status':'command_failed','failure':'RuntimeError: nonzero command exit'};refuse('second failed command rejected',lambda:ns['v13_receipt_exit'](inputs,failed_job,other,bad))
# Extract only the pure retained /proc-stat parser; it receives retained strings, never process files.
legacy_path=str(E/'launch-persistent-string-promotion-actual-v9.py');lt=ast.parse(raws[legacy_path]);parse=next(n for n in lt.body if isinstance(n,ast.FunctionDef)and n.name=='parse_proc_stat');legacy_ns={'re':re};exec(compile(ast.Module(body=[n for n in lt.body if isinstance(n,ast.FunctionDef)and n.name in {'require','integer','parse_proc_stat'}],type_ignores=[]),'<retained-stat-string-parser>','exec'),legacy_ns)
preflight=inputs.doc(ns['V13_G7_ANCHORS']['preflight']);root=inputs.doc(ns['V13_G7_ANCHORS']['root_actual']);receipt=inputs.doc(archive_ref)
ns['v13_generation7_controls'](pres_job,preflight,receipt,root,legacy_ns);checks.append('exact archive four-control raw ancestry and worker-parent join')
for label,mutate in [('omitted control',lambda j,p,r,q:j['control_pids'].pop()),('raw start-tick mismatch',lambda j,p,r,q:p['launcher_observed_ancestry'][0].update(start_ticks=1)),('wrong worker parent',lambda j,p,r,q:r['leader'].update(ppid=1))]:
 j,pf,rc,rr=map(copy.deepcopy,(pres_job,preflight,receipt,root));mutate(j,pf,rc,rr);refuse('archive control rejects '+label,lambda j=j,pf=pf,rc=rc,rr=rr:ns['v13_generation7_controls'](j,pf,rc,rr,legacy_ns))
post_ref=ns['FIXED']['post'];post_source=raws[post_ref[0]];collection=inputs.doc(ns['V13_G7_ANCHORS']['collection']);outcome=inputs.doc(ns['V13_G7_ANCHORS']['outcome']);template=inputs.doc(ns['V13_G7_ANCHORS']['template']);argv=template['argv'][:];argv[-1]=ns['V13_G7_ANCHORS']['root_source']['sha256']
validator=ns['v13_generation7_collection_validator'](post_source,ns['V13_G7_COLLECTION_SCHEMA'],0);validator(collection,argv,outcome);checks.append('retained actual87576 full11 passes exact4predicate pure adapter')
ck('exact observed three actual chunks',[x['tool_result']['chunk_id']for x in [collection['start'],*collection['collections']]]==['c4b467','8c90a4','9565ee'])
ck('exact all-token command differs from ordinary shlex join but splits identically',collection['start']['arguments']['cmd']==ns['v13_exact_all_token_quote'](argv)and collection['start']['arguments']['cmd']!=shlex.join(argv)and shlex.split(collection['start']['arguments']['cmd'])==argv)
for label,mutate in [('ordinary shlex join',lambda d:d['start']['arguments'].update(cmd=shlex.join(argv))),('equivalent extra whitespace',lambda d:d['start']['arguments'].update(cmd=' '+d['start']['arguments']['cmd'])),('dropped poll timestamp',lambda d:d['collections'][0].pop('recorded_utc')),('wrong collection schema',lambda d:d.update(schema='generic')),('top result differs',lambda d:d['tool_result'].update(exit_code=1))]:
 bad=copy.deepcopy(collection);mutate(bad);refuse('full11 rejects '+label,lambda bad=bad:validator(bad,argv,outcome))
for code in [True,1,-15]:refuse('adapter construction rejects nonzero or bool '+repr(code),lambda code=code:ns['v13_generation7_collection_validator'](post_source,ns['V13_G7_COLLECTION_SCHEMA'],code))
refuse('adapter rejects wrong schema',lambda:ns['v13_generation7_collection_validator'](post_source,'generic',0));refuse('adapter rejects changed validator source',lambda:ns['v13_generation7_collection_validator'](post_source+b'\n',ns['V13_G7_COLLECTION_SCHEMA'],0))
for tokens in [[],['plain','with space',"with'quote",'line\nend']]:ck('all-token encoder exact shell roundtrip '+repr(tokens),shlex.split(ns['v13_exact_all_token_quote'](tokens))==tokens)
refuse('encoder rejects nonstring argv',lambda:ns['v13_exact_all_token_quote'](['ok',True]))
wrong_sid={**pres_job,'session_id':87575};ck('G7 schema cannot fall through on wrong session',ns['v13_generation7_job'](wrong_sid)is True)
# Interface audit only: whole later_history, failed-job raw-union walk and preservation receipt were not executed here.
ck('raw48634 metadata uses exact path/hash descriptors',"set(value)=={'path','sha256'}"in b['v13_failed_job_controls']and 'ppid_from_raw_stat'not in b['v13_failed_job_controls'])
ck('positive failed receipt route precedes unchanged prior routes','return v12_receipt_exit(inputs,job,receipt_ref,receipt)'in b['v13_receipt_exit'])
ck('source route keeps exact956input589raw and3218archive unions',all(x in b['v13_failed_job_controls']for x in ['len(declared_inputs)==956','len(declared_raw)==589'])and 'len(expected_inputs)==3218'in b['v13_generation7_preservation_receipt'])
result={'schema':'persistent_string_promotion_v13_route_component_independent_source_review_v1','component_source_correspondence_passed':True,'source_blocking_findings':[],'source':manifest['selected_source'],'author_manifest':{'path':str(H/'source-manifest.json'),'sha256':checked[str(H/'source-manifest.json')]},'author_freeze':{'path':str(H/'source-freeze.json'),'sha256':checked[str(H/'source-freeze.json')]},'check_count':len(checks),'checks':checks,'checked_files':checked,'checked_file_count':len(checked),'pure_actual_terminal_adapter_executed':True,'retained118_receipt_exit_selection_checked':True,'retained_archive_raw_control_parser_checked':True,'full_later_history_executed':False,'full_failed_control_union_function_executed':False,'full_archive_preservation_receipt_function_executed':False,'current_processes_or_native_payloads_read':False,'actual_boundary_input_map_constructed':False,'runtime_feasible':False,'runtime_admission_verified':False,'known_runtime_blocker':{'source':'parent-reported stat-only census; not independently observed by this reviewer','required_present_count':16806,'required_present_bytes':2136821349,'with_frozen_route_evidence_count':16841,'with_frozen_route_evidence_bytes':2152386868,'maximum_inputs_unchanged':16384,'maximum_aggregate_bytes_unchanged':2147483648,'pruning_or_capacity_increase_performed':False},'scope':'Finite pinned source and retained JSON only. Native receipt path labels resolve solely to authenticated retained repository JSON copies. Selected pure validator, receipt-exit, source-prefix membership and raw-string control functions ran in memory; no author fixture entrypoint or full inherited runtime history was executed. Source correspondence does not imply physical boundary admission or feasible capacity.','execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=O/'review.json'
with p.open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'passed':True,'check_count':len(checks),'checked_files':len(checked),'review':{'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'bytes':p.stat().st_size},'runtime_feasible':False,'full_port_complete':False},sort_keys=True))
