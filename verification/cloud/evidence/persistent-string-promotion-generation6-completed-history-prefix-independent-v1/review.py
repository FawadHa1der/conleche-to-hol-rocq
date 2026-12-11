import ast,copy,datetime,hashlib,json,math,pathlib,shlex
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-generation6-completed-history-prefix-v1';OWN=pathlib.Path(__file__).parent
checked={};checks=[]
def need(v,m):
 if not v:raise AssertionError(m)
 checks.append(m)
def raw(p,h=None):
 p=pathlib.Path(p);need(p.is_absolute() and p.resolve(strict=True)==p and p.is_file(),'canonical metadata/source path')
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest();need(h is None or d==h,'exact pinned SHA '+str(p));checked[str(p)]=d;return b
def doc(p,h=None):
 def pairs(rows):
  out={}
  for k,v in rows:
   if k in out:raise ValueError('duplicate key')
   out[k]=v
  return out
 return json.loads(raw(p,h),object_pairs_hook=pairs)
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def load(d):return doc(d['path'],d['sha256'])
def flag(d):need(d['proof_acceptance'] is False and d['full_port_complete'] is False,'false proof and full flags')
def utc(v):
 d=datetime.datetime.fromisoformat(v);need(d.utcoffset()==datetime.timedelta(0),'UTC timestamp');return d
def terminal(c,sid,exit_code,chunks,argv,out):
 need(set(c)==set('schema recorded_utc session_id tool arguments tool_result start collections direct_tool_terminal_collected proof_acceptance full_port_complete'.split()),'full11 terminal fields')
 need(c['session_id']==sid and c['direct_tool_terminal_collected'] is True,'actual session and terminal assertion');flag(c)
 calls=[c['start'],*c['collections']];need([x['tool_result']['chunk_id']for x in calls]==chunks,'all exact raw chunk IDs')
 need(calls[0]['tool']=='exec_command' and calls[0]['arguments']['cmd']==shlex.join(argv) and calls[0]['arguments']['workdir']==str(R),'independent exact source-template dispatch')
 times=[];output=''
 for i,x in enumerate(calls):
  need(set(x)==({'tool','arguments','tool_result','recorded_utc'}if i else {'tool','arguments','tool_result'}),'exact call wrapper')
  if i:
   times.append(utc(x['recorded_utc']));need(x['tool']=='write_stdin' and x['arguments']['session_id']==sid and x['arguments'].get('chars','')=='','same polled session')
  result=x['tool_result'];need({'chunk_id','wall_time_seconds','original_token_count','output'}<=set(result)<=set('chunk_id wall_time_seconds original_token_count output exit_code session_id'.split()),'raw result shape')
  need(type(result['wall_time_seconds'])in(int,float)and math.isfinite(result['wall_time_seconds'])and result['wall_time_seconds']>=0 and type(result['original_token_count'])is int and result['original_token_count']>=0 and type(result['output'])is str,'typed raw results')
  need(result.get('session_id')==sid and 'exit_code'not in result if i<len(calls)-1 else type(result.get('exit_code'))is int and result['exit_code']==exit_code and 'session_id'not in result,'only final return terminal')
  output+=result['output']
 need(times==sorted(times) and times[-1]<=utc(c['recorded_utc']),'timed poll chronology')
 need(all(c[k]==calls[-1][k]for k in ('tool','arguments','tool_result')),'top terminal equals final call')
 need(json.loads(output)==out and output.endswith('\n'),'full exact persisted outcome in actual stdout')

manifest=doc(H/'manifest.json','a9532108a40030a4aee63294c23d670972a4413b290ca55dff56599fcf610441')
freeze=doc(H/'freeze.json','d4024e1eef095170b5b46aec6a8f855856d7e8a984ddc5a46222f4cbd089b071')
need(freeze['manifest']['sha256']==checked[str(H/'manifest.json')],'author freeze binds manifest')
for p,h in manifest['checked_source_and_retained_metadata'].items():
 need(pathlib.Path(p).suffix in ('.json','.py') and str(E)in p or str(C)in p,'finite source/metadata closure');raw(p,h)
need(len(manifest['checked_source_and_retained_metadata'])==26 and sum(pathlib.Path(p).stat().st_size for p in manifest['checked_source_and_retained_metadata'])==manifest['total_bytes'],'author finite 26-file closure')
h=doc(H/'history.json','5059f19454b60494578f1c62d94fb7f1605a4a68aa4ea71a69cd9ec3cf54b0d9')
status=doc(H/'partial-admission-status.json','34ceaa5cbe1679b09e3dac6294dbba76cfa73934a62f30bd4b8feb04f81b8193')
vectors=doc(H/'vectors.json','44ac6bc98bd6de1b4d5ca6686f00a197684bc3a3649d09526ac1ebe8072a3704')
prior=doc(E/'persistent-string-promotion-boundary-bindings-v6/post-disposition-history.json','f4ff46595461716b672b384ed4ebd099d2f0425e1ada183411a64e0c637f477f')
eight=doc(E/'persistent-string-promotion-generation6-preservation-metadata-v1/history.json','73f6559974fd324808a39b9f75dd4e75b4dfb28eb815b9b6eab8c33eed70831a')
rootpath=C/'persistent-string-promotion-generation6-failure-preservation-root-disposition-v1.json';preservation=doc(rootpath,'03328d58931aa11aad7a1477426df833215faf304b636b71bf4098808de8fa1c')
root=doc(C/'persistent-string-promotion-generation6-preservation-root-actual-review-v1.json','563ecd8e55fd038c4b3a535178bfd225ee84935c0b84e14fc14518a9e7fed92c')
peer=doc(C/'persistent-string-promotion-generation6-preservation-independent-actual-review-v1.json','d7c29b653d67285e6e2a54a31b660f00629198b5d4b063b44f265eb0fdeb85d2')
need(set(h)==set(prior) and len(h)==10 and h['schema']==prior['schema'],'unchanged closed10 v7 history schema')
need(h['issuer']=='source_candidate' and h['all_jobs_since_disposition_listed'] is False and h['all_command_receipts_listed'] is True,'candidate authority and global completeness fail closed')
need(h['jobs'][:7]==prior['jobs']==eight['jobs'][:7] and h['root_disposition']==prior['root_disposition'],'exact unchanged seven prior jobs and original root disposition')
need(h['jobs'][3]['session_id'] is None and len(h['jobs'][3]['receipt_refs'])==1 and h['jobs'][3]['exit_code']==1,'genuine null-session failed archive retains its one receipt')
expected=copy.deepcopy(eight['jobs'][7]);expected['preservation']=ref(rootpath)
need(h['jobs'][7]==expected,'failed70628 changes only completed root preservation descriptor')
need(preservation['failed_collection']==expected['collection'] and preservation['failed_session']==70628 and preservation['preserved_by_sessions']==[20696] and preservation['independent_review']==ref(C/'persistent-string-promotion-generation6-preservation-independent-actual-review-v1.json'),'final preservation joins failure and actual peer')
need(preservation['whole_generation_manifest']==peer['whole_generation_manifest'] and preservation['whole_generation_preserved']is True and preservation['originals_unchanged']is True and preservation['usable_as_origin']is False,'preservation evidence scope')
archive=h['jobs'][8];O=E/'persistent-string-promotion-generation6-preservation-actual-v1'
receipt=doc(O/'retained-attempt/receipt.json','0f256052649ed82032bb07b883967eb8b310b474523e5e067f21b7c6ca9f0524');apre=doc(O/'preflight.json')
need(set(archive)==set(prior['jobs'][0]) and archive['role']=='whole_failed_generation_preservation' and archive['session_id']==20696 and archive['exit_code']==0 and archive['actual_command_count']==1 and archive['all_command_receipts_listed']is True and archive['preservation']is None,'exact archive completed-job shape')
out=load(archive['outcome']);start=load(archive['launch_start']);collection=load(archive['collection'])
need(archive['outcome_schema']==out['schema'] and archive['collection_schema']==collection['schema'] and archive['collection']==peer['preservation_collections'][0],'archive type and peer joins')
need(archive['receipt_refs']==[{'path':str(pathlib.Path(out['attempt'])/'receipt.json'),'sha256':out['receipt_sha256']}] and archive['receipt_refs'][0]['sha256']==checked[str(O/'retained-attempt/receipt.json')],'archive declared original receipt joins retained actual receipt')
need(archive['control_pids']==sorted(r['pid']for r in apre['launcher_observed_ancestry'][:-1])==[138476,138478,138479,138480] and apre['launcher_observed_ancestry'][-1]['pid']==599,'exact four archive task controls, persistent service excluded')
need(start['root_review_sha256']=='2fdd390351b860e35b6fcb18d60b4d067cec0199f0689e95ac4ebf684d12c813','exact accepted root source review')
template=doc(E/'persistent-string-promotion-generation6-preservation-root-source-v1/command-template.json');argv=list(template['argv']);argv[-1]=start['root_review_sha256']
terminal(collection,20696,0,['b61bf2','656fe3','27611d'],argv,out)
failedout=load(expected['outcome']);failedcoll=load(expected['collection']);template=doc(E/'persistent-string-promotion-recovery-gate-source-v11/guard-command-template.json');argv=list(template['argv']);argv[-1]=failedout['root_gate_sha256']
terminal(failedcoll,70628,1,['fcfa63','56550b','3783ba','f9ae8f','a367fe','53318d','8aa122'],argv,failedout)
pre=load(eight['prior_preflight'])
need(pre['root_scheduling_gate']['leaders']==eight['prior_leaders'] and pre['root_scheduling_gate']['required_absent_pids']==eight['prior_controls'],'prior accepted 467/42 vectors authenticated against actual preflight')
need(eight['leaders']==eight['prior_leaders']+eight['new_leaders'] and len(eight['new_leaders'])==115,'115 failed receipts extend prior vector')
need(vectors['leaders']==eight['leaders']+[receipt['leader']] and len(vectors['leaders'])==583,'exact new archive leader extends full 583 vector')
controls=sorted(set(eight['required_absent_pids'])|set(archive['control_pids']))
need(h['all_known_control_pids']==vectors['required_absent_pids']==controls and len(controls)==51 and 599 not in controls,'exact 51-control union')
need(sum(len(j['receipt_refs'])for j in prior['jobs'])==233 and sum(len(j['receipt_refs'])for j in h['jobs'])==349 and 467-233==234 and 234+349==583,'234 earlier baseline plus349 included receipts equals583')
need([j['session_id']for j in h['jobs']]==[72360,87689,35992,None,46479,73700,64642,70628,20696],'exact ordered nine sessions')
need(all(j['actual_command_count']==len(j['receipt_refs']) and j['all_command_receipts_listed']is True for j in h['jobs']),'every included job receipt count complete')
need(status['history']==ref(H/'history.json') and status['vectors']==ref(H/'vectors.json') and status['mandatory_for_any_interpretation_of_history']is True,'mandatory SHA-bound status')
need(status['excluded_job']['session_id']==42707 and status['excluded_job']['terminal_evidence_included_in_this_prefix']is False and status['excluded_job']['subsequent_terminal_reported_to_author']is True,'excluded diagnostic terminal correctly distinguished from prior running observation')
for d in (h,status,vectors,manifest,freeze,preservation,root,peer,eight):flag(d)
for k in ('complete_for_future_admission','current_absence_observed','execution_authorization','root_history_issued','runtime_history_validator_must_accept'):need(status[k]is False,'no authority '+k)
helperpath=E/'persistent-string-promotion-recovery-gate-source-v11/recovery_operational_v11.py';helper=raw(helperpath,'df8bb6ce5aeab71a49c9ce675f7655a7e1bf6d791cb016cecddc7298585d56b1').decode()
fn=next(n for n in ast.parse(helper).body if isinstance(n,ast.FunctionDef)and n.name=='later_history')
def exact(d,keys,label):need(set(d)==set(keys.split()),label)
ns={'v11_history_require_activation':lambda:None,'exact':exact,'need':need,'same':lambda a,b:a==b}
exec(compile(ast.Module(body=[fn],type_ignores=[]),'<pure later_history rejection fixture>','exec'),ns)
class Reader:
 def __init__(self,value):self.value=value
 def doc(self,ref):return self.value
for label,value,expected_error in [('authority',h,'post-disposition history authority'),('completeness',{**h,'issuer':'root'},'complete later history assertions')]:
 try:ns['later_history'](Reader(value),{}, {'disposition':h['root_disposition']},None,None)
 except AssertionError as ex:need(str(ex)==expected_error,'pure runtime prefix rejection '+label)
 else:raise AssertionError('candidate incorrectly admitted')
raw(__file__)
review={'schema':'persistent_string_promotion_generation6_completed_history_prefix_independent_review_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'reviewer':'held_draft_independent','history':ref(H/'history.json'),'mandatory_status':ref(H/'partial-admission-status.json'),'vectors':ref(H/'vectors.json'),'source_metadata_review_passed':True,'blocking_findings':[],'nine_completed_jobs_internally_complete':True,'complete_for_future_admission':False,'current_absence_observed':False,'execution_authorization':False,'root_history_issued':False,'native_payloads_read':False,'archive_decoded':False,'runtime_validation_performed':False,'pure_runtime_rejection_checks':2,'check_count':len(checks),'checks':checks,'checked_files':dict(sorted(checked.items())),'proof_acceptance':False,'full_port_complete':False}
with (OWN/'review.json').open('x')as f:json.dump(review,f,sort_keys=True,indent=2);f.write('\n')
raw(OWN/'review.json');print(json.dumps({'status':'passed','review':ref(OWN/'review.json'),'checks':len(checks),'checked_files':len(checked),'full_port_complete':False},sort_keys=True))
