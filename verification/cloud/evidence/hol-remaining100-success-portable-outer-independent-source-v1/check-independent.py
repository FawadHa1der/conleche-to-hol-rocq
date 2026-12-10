"""Independent source/fictional checks; no operational main or actual payload reads."""
import ast, copy, datetime, hashlib, json, re, sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq'); C=R/'verification/cloud'; E=C/'evidence'
P=E/'hol-remaining100-success-portable-outer-independent-source-v1'
S=E/'hol-remaining100-success-portable-outer-source-v1'
W=E/'hol-remaining100-success-portable-source-v2'
B=E/'hol-remaining100-success-portable-binding-v1'
SOURCE=S/'launcher.py'
FILES={
 str(SOURCE):'dfd0c858460f8e733dcf13953a931dbe94e0fb1e6768116646aee34c11dce0f0',
 str(W/'worker.py'):'7168d6004360732d37a0f91d2bc3fab5d7e97e53816bb30b88aef0118d5ecab2',
 str(W/'make-recipe.py'):'19d21ec0eecb3b2ad97a3f12e8fc58150c8c08fd90733d8aecd5c0ac1e4f64b7',
 str(E/'guard-hol-remaining100-completed-audit-v3.py'):'78662532b88691c4624dbd4f79e421cf3078fb819d2d102100dd5e5a4738d902',
 str(E/'hol-remaining100-success-preservation-outer-source-v2/launcher.py'):'d855a64849aa0e4280fecb3ebdb19d8458505ec44909d82154b9881e42c69949',
 str(B/'root-bindings.json'):'b83f0f363482a7423a969dee7c89481a78b3abd4cd28ac689f29fbfcb21df350',
 str(B/'root-concrete-recipe.json'):'4993ae0aa073d6d6bd7898a3b00cbe7ea8099d5e1be04d85714fcf21eb487579',
 str(B/'historical-history.json'):'8fbcb5d23b069dc80a00f091356fb7d25495164e008ed3362f63d521b8196835',
 str(B/'root-materialization-observation.json'):'e4a494d2c08f1e6e2882aa6ce26001ebda3d9512d0c4da8559aa6f31c3e8b9bc',
 str(C/'hol-remaining100-success-portable-root-source-review-v2.json'):'c3cab13ca841247a8b399507f13dc699d023b5a561f8b613463b3023f96f0a71',
}
def canonical(v):return json.dumps(v,sort_keys=True,separators=(',',':'),allow_nan=False)
def same(a,b):return type(a)is type(b) and (a.keys()==b.keys() and all(same(a[k],b[k])for k in a) if type(a)is dict else len(a)==len(b) and all(same(x,y)for x,y in zip(a,b)) if type(a)is list else a==b)
cache={}; checks=[]
for path,digest in FILES.items():
 raw=Path(path).read_bytes();assert len(raw)<2**21 and hashlib.sha256(raw).hexdigest()==digest,path;cache[path]=raw
def check(name,value):
 assert value,name
 checks.append({'kind':'structural','name':name})
def selected(tree,names,ns):
 nodes=[n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name in names]
 assert len(nodes)==len(names) and {n.name for n in nodes}==set(names)
 exec(compile(ast.Module(body=nodes,type_ignores=[]),'<selected-pure-source>','exec'),ns)
tree=ast.parse(cache[str(SOURCE)]); ns={'Path':Path,'re':re,'datetime':datetime}
for node in tree.body:
 if isinstance(node,ast.Assign):exec(compile(ast.Module(body=[node],type_ignores=[]),'<source-constants>','exec'),ns)
selected(tree,{'require','reference','validate_retained_absence','history_reference','validate_history','fresh_absence','validate_disposition'},ns)
g={'datetime':datetime,'re':re}
selected(ast.parse(cache[str(E/'guard-hol-remaining100-completed-audit-v3.py')]),{'require','integer','timestamp','leader','identity_key','parse_observation','parse_fresh_proc_stat','GroupScanRefusal'},g)
g.update(same=same,strict_json=json.loads,lexical=lambda v:Path(v))
base=ast.parse(cache[str(E/'hol-remaining100-success-preservation-outer-source-v2/launcher.py')])
old={n.name:ast.dump(n,include_attributes=False)for n in base.body if isinstance(n,ast.FunctionDef)}
new={n.name:ast.dump(n,include_attributes=False)for n in tree.body if isinstance(n,ast.FunctionDef)}
unchanged=['require','checked','selected','helpers','canonical','utc','save','reference','validate_retained_absence','process_identity','validate_receipt','collect_receipt']
for name in unchanged:check('conserved '+name,new[name]==old[name])
check('closed final function set',set(new)==set(old)|{'history_reference','validate_history'})
check('fixed workerV2 source',str(ns['WORKER'])==str(W/'worker.py') and ns['WORKER_SHA']==FILES[str(W/'worker.py')])
check('fixed exact concrete recipe',ns['RECIPE_SHA']==FILES[str(B/'root-concrete-recipe.json')] and ns['EXPECTED_INPUT_COUNT']==20)
check('fixed exact historical record',ns['HISTORY_SHA']==FILES[str(B/'historical-history.json')])
recipe=json.loads(cache[str(B/'root-concrete-recipe.json')]);binding=json.loads(cache[str(B/'root-bindings.json')]);history_actual=json.loads(cache[str(B/'historical-history.json')])
factory={};exec(compile(cache[str(W/'make-recipe.py')],'<reviewed-pure-factory>','exec'),factory)
made=factory['make_recipe'](cache[str(W/'worker.py')],binding,FILES[str(B/'root-bindings.json')])
check('complete exact pure recipe reproduction',canonical(made)==canonical(recipe))
check('exact20input5output census',len(recipe['exact_input_sha256'])==20 and len(recipe['expected_output_paths'])==5)
check('actual positive parts vector',recipe['expected_part_sizes']==[50331648,50331648,49558822])
check('complete byte count',sum(recipe['expected_part_sizes'])==binding['archive']['bytes']==150222118)
check('unchanged serial resource policy',same(recipe['policy'],{'rss_cap_bytes':2*2**30,'reserve_bytes':7*2**30,'timeout_seconds':600,'sampling_seconds':0.1,'lock':'/workspace/.proof-linux/proof.lock'}))
check('source recipe has no launch authority',all(recipe[k]is False for k in ('ready','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete')))
check('actual historical record makes no live absence claim',history_actual['actual_live_absence_claimed']is False and len(history_actual['leaders'])==235 and len(history_actual['all_known_control_pids'])==18)
check('exact17binding has no authority',len(binding)==17 and all(binding[k]is False for k in ('compiler_launch_authorized','proof_acceptance','full_port_complete')))
main=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='main')
try_node=next(n for n in main.body if isinstance(n,ast.Try))
check('identity acquisition is first protected instruction',ast.unparse(try_node.body[0])=='launcher_identity = process_identity(os.getpid(), h)')
check('activation checked both before preparation and before dispatch',sum(isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='validate_disposition'for n in ast.walk(main))==2)
check('main retains literal resource thresholds',"memory['effective_headroom_bytes'] >= 9 * 2 ** 30 and disk.free >= 4 * 2 ** 30"in ast.unparse(main))
check('operational call entry preserved under name guard',isinstance(tree.body[-1],ast.If)and ast.unparse(tree.body[-1].test)=="__name__ == '__main__'")

# Exact function code with explicitly rebound fictional hash roots. Every byte
# callback verifies its requested digest. Frozen production constants above are
# independently checked; this does not validate the actual archived history.
def raw_stat(pid,ppid,pgrp,tick,comm='fictional'):
 fields=['R']+['0']*49;fields[1]=str(ppid);fields[2]=str(pgrp);fields[3]=str(pgrp);fields[19]=str(tick)
 return f'{pid} ({comm}) '+ ' '.join(fields)+'\n'
def identity(pid,ppid):return {'pid':pid,'ppid':ppid,'pgrp':46295,'session':46295,'start_ticks':pid+100,'state':'R','raw_stat':raw_stat(pid,ppid,46295,pid+100)}
def initial():
 leaders=[{'pid':1000+i,'pgrp':1000+i,'ppid':500,'start_ticks':100+i,'rss_bytes':0,'state':'S'}for i in range(234)]
 prior={'schema':'hol_remaining100_completed_audit_root_absence_v3','leaders':leaders,'groups':list(range(1000,1234)),'all_known_launcher_pids':list(range(500,516)),
        'observations':[{'pid':90000,'pgrp':90000,'start_ticks':99,'state':'R','raw_stat':raw_stat(90000,1,90000,99)}],'members':[],'errors':[],'disappeared':[],
        'finished_utc':'2030-01-01T00:00:00+00:00','proof_acceptance':False,'full_port_complete':False}
 leader={'pid':46300,'pgrp':46300,'ppid':46299,'start_ticks':1731039,'rss_bytes':0,'state':'R'}
 receipt={'schema':1,'runner_sha256':ns['RUNNER_SHA'],'scope':'command execution evidence only','exit_code':0,'status':'command_passed_not_proof_accepted','leader':leader,
          'started_utc':'2030-01-01T00:00:02+00:00','finished_utc':'2030-01-01T00:00:03+00:00','proof_acceptance':False,'full_port_complete':False}
 outcome={'schema':'hol_remaining100_success_preservation_outer_outcome_v1','outer_exit_code':0,'all_command_receipts_listed':True,
          'source':ns['reference'](ns['ARCHIVE_OUTER'],ns['ARCHIVE_OUTER_SHA']),'recipe':ns['reference'](ns['ARCHIVE_RECIPE'],ns['ARCHIVE_RECIPE_SHA']),
          'launcher_pid':46296,'runner_pid':46299,'control_pids':[46296,46299],'launcher_identity':identity(46296,46295),'runner_identity':identity(46299,46296),
          'started_utc':'2030-01-01T00:00:01+00:00','finished_utc':'2030-01-01T00:00:04+00:00','proof_acceptance':False,'full_port_complete':False}
 return {'prior':prior,'receipt':receipt,'outcome':outcome,'history_overrides':{},'observation_overrides':{},'collection_overrides':{}}
def prepare(f):
 blobs={}
 def put(path,value):
  raw=canonical(value).encode();blobs[str(path)]=raw;return {'path':str(path),'sha256':hashlib.sha256(raw).hexdigest()}
 receipt_ref=put('/workspace/fictional/receipt.json',f['receipt'])
 outcome=f['outcome'];outcome['receipt_refs']=[receipt_ref]
 outcome_ref=put('/workspace/fictional/outcome.json',outcome)
 collection={'tool':'write_stdin','session_id':72360,'tool_result':{'exit_code':0,'output':canonical(outcome)},'recorded_utc':'2030-01-01T00:00:05+00:00','proof_acceptance':False,'full_port_complete':False}
 collection.update(f['collection_overrides'])
 if 'tool_result' in f['collection_overrides']:
  collection['tool_result']=dict(collection['tool_result']);collection['tool_result']['output']=canonical(outcome)
 collection_ref=put('/workspace/fictional/collection.json',collection)
 observation={'schema':'hol_remaining100_success_preservation_root_evidence_observation_v1','issuer':'root','complete_start_poll_terminal_checked':True,'all_inputs_reread_unchanged':True,
  'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False,'actual_tool_session':72360,'actual_tool_exit_code':0,
  'receipt':receipt_ref,'tool_collection':collection_ref,'checked_files':{r['path']:r['sha256']for r in (receipt_ref,outcome_ref,collection_ref)},
  'leader':f['receipt']['leader'],'control_pids':outcome['control_pids'],'launcher_identity':outcome['launcher_identity'],'runner_identity':outcome['runner_identity'],
  'finished_utc':'2030-01-01T00:00:06+00:00'}
 observation.update(f['observation_overrides']);obs_ref=put(ns['ARCHIVE_OBSERVATION'],observation);prior_ref=put(ns['ABSENCE'],f['prior'])
 ns['ARCHIVE_OBSERVATION_SHA']=obs_ref['sha256'];ns['ABSENCE_SHA']=prior_ref['sha256']
 hist={'schema':'hol_remaining100_success_portable_historical_history_v1','issuer':'root','recorded_utc':'2030-01-01T00:00:07+00:00','prior_absence':prior_ref,
  'archive_root_observation':obs_ref,'archive_receipt':receipt_ref,'archive_outer_outcome':outcome_ref,'archive_tool_collection':collection_ref,
  'leaders':sorted(f['prior']['leaders']+[f['receipt']['leader']],key=lambda r:(r['pid'],r['pgrp'],r['start_ticks'])),
  'all_known_control_pids':sorted(set(f['prior']['all_known_launcher_pids'])|{46296,46299}),
  'all_jobs_since_prior_absence_listed':True,'actual_live_absence_claimed':False,'proof_acceptance':False,'full_port_complete':False}
 hist.update(f['history_overrides'])
 def file_bytes(path,digest):
  raw=blobs[str(path)];assert hashlib.sha256(raw).hexdigest()==digest,'fictional input digest mismatch';return raw
 return hist,{**g,'file_bytes':file_bytes}
def case(name,change=None,refuse=False):
 f=initial()
 if change:change(f)
 hist,h=prepare(f)
 try:leaders,pids=ns['validate_history'](hist,h)
 except (ValueError,TypeError,KeyError,AssertionError):assert refuse,name
 else:assert not refuse and len(leaders)==235 and len(pids)==18,name
 checks.append({'kind':'refusal'if refuse else'positive','name':name})
case('true-hash complete fictional union')
case('raw comm contains delimiter and newline',lambda f:f['outcome']['runner_identity'].update(raw_stat=raw_stat(46299,46296,46295,46399,'a) b\n c')))
case('old leader order is explicitly normalized',lambda f:f['prior']['leaders'].reverse())
mutations={
 'live absence claim':lambda f:f['history_overrides'].update(actual_live_absence_claimed=True),
 'history extra scan field':lambda f:f['history_overrides'].update(observations=[]),
 'history nonroot issuer':lambda f:f['history_overrides'].update(issuer='other'),
 'missing job completeness':lambda f:f['history_overrides'].update(all_jobs_since_prior_absence_listed=False),
 'history proof flag':lambda f:f['history_overrides'].update(proof_acceptance=True),
 'history full flag':lambda f:f['history_overrides'].update(full_port_complete=True),
 'missing receipt parent union':lambda f:f['history_overrides'].update(all_known_control_pids=list(range(500,516))+[46296]),
 'extra history control':lambda f:f['history_overrides'].update(all_known_control_pids=list(range(500,516))+[46296,46299,50001]),
 'history leader omitted':lambda f:f['history_overrides'].update(leaders=f['prior']['leaders']),
 'history wrong chronology':lambda f:f['history_overrides'].update(recorded_utc='2030-01-01T00:00:05+00:00'),
 'history naive timestamp':lambda f:f['history_overrides'].update(recorded_utc='2030-01-01T00:00:07'),
 'missing old control':lambda f:f['prior']['all_known_launcher_pids'].pop(),
 'boolean old control':lambda f:f['prior']['all_known_launcher_pids'].__setitem__(0,True),
 'missing old leader':lambda f:f['prior']['leaders'].pop(),
 'old observation contains forbidden control':lambda f:f['prior']['observations'].append({'pid':500,'pgrp':90001,'start_ticks':2,'state':'R','raw_stat':raw_stat(500,1,90001,2)}),
 'old observation errors':lambda f:f['prior'].update(errors=['fictional']),
 'root observation lacks complete collection':lambda f:f['observation_overrides'].update(complete_start_poll_terminal_checked=False),
 'root observation lacks complete reads':lambda f:f['observation_overrides'].update(all_inputs_reread_unchanged=False),
 'root observation compiler authority':lambda f:f['observation_overrides'].update(compiler_launch_authorized=True),
 'root observation bool exit':lambda f:f['observation_overrides'].update(actual_tool_exit_code=False),
 'root observation wrong session':lambda f:f['observation_overrides'].update(actual_tool_session=72361),
 'root observation wrong leader':lambda f:f['observation_overrides'].update(leader={}),
 'root observation omitted pins':lambda f:f['observation_overrides'].update(checked_files={}),
 'root observation missing control':lambda f:f['observation_overrides'].update(control_pids=[46296]),
 'collection bool exit':lambda f:f['collection_overrides'].update(tool_result={'exit_code':False,'output':canonical(f['outcome'])}),
 'collection wrong session':lambda f:f['collection_overrides'].update(session_id=72361),
 'collection false terminal':lambda f:f['collection_overrides'].update(tool_result={'exit_code':1,'output':canonical(f['outcome'])}),
 'outcome bool exit with regenerated stdout':lambda f:f['outcome'].update(outer_exit_code=False),
 'outcome missing receipt completeness':lambda f:f['outcome'].update(all_command_receipts_listed=False),
 'outcome missing control with regenerated stdout':lambda f:f['outcome'].update(control_pids=[46296]),
 'outcome boolean runner PID':lambda f:f['outcome'].update(runner_pid=True),
 'outcome duplicate controls':lambda f:f['outcome'].update(control_pids=[46296,46299,46299]),
 'receipt bool exit':lambda f:f['receipt'].update(exit_code=False),
 'receipt failure':lambda f:f['receipt'].update(status='command_failed',exit_code=1),
 'receipt boolean parent':lambda f:f['receipt']['leader'].update(ppid=True),
 'receipt absent parent':lambda f:f['receipt']['leader'].update(ppid=0),
 'receipt launcher used as parent':lambda f:f['receipt']['leader'].update(ppid=46296),
 'receipt wrong process group':lambda f:f['receipt']['leader'].update(pgrp=46301),
 'receipt unknown state':lambda f:f['receipt']['leader'].update(state='?'),
 'runner raw start mismatch':lambda f:f['outcome']['runner_identity'].update(start_ticks=99),
 'runner raw group boolean':lambda f:f['outcome']['runner_identity'].update(pgrp=True),
 'runner raw parent mismatch':lambda f:f['outcome']['runner_identity'].update(ppid=1),
 'runner raw state invalid':lambda f:f['outcome']['runner_identity'].update(raw_stat=raw_stat(46299,46296,46295,46399).replace(') R ',') ? ')),
 'runner raw numeric tail invalid':lambda f:f['outcome']['runner_identity'].update(raw_stat=raw_stat(46299,46296,46295,46399).rstrip()[:-1]+'x\n'),
 'runner parent not launcher':lambda f:f['outcome']['runner_identity'].update(ppid=123,raw_stat=raw_stat(46299,123,46295,46399)),
}
for name,mutation in mutations.items():case(name,mutation,True)

# Routing-only scan callbacks; no process scanner is selected or executed.
hist,h=prepare(initial());known_leaders,known_controls=ns['validate_history'](hist,h)
for pid in (90000,46299,500):
 seen=[]
 def fake_scan(leaders):
  assert same(leaders,known_leaders);seen.append(True)
  return {'observations':[{'pid':pid}],'members':[],'errors':[],'disappeared':[]}
 try:scan=ns['fresh_absence'](known_leaders,known_controls,{**h,'scan_groups':fake_scan})
 except g['GroupScanRefusal'] as exc:
  assert pid in known_controls and exc.report['all_known_launcher_pids']==known_controls
  checks.append({'kind':'refusal','name':'final mock scan retains known control '+str(pid)})
 else:
  assert pid not in known_controls and scan['leaders']==known_leaders and scan['all_known_launcher_pids']==known_controls
  checks.append({'kind':'positive','name':'final mock scan consumes complete derived union'})
 assert seen==[True]

counts={kind:sum(r['kind']==kind for r in checks)for kind in ('positive','refusal','structural')}
result={'schema':'hol_success_portable_outer_independent_source_checks_v1','source':{'path':str(SOURCE),'sha256':FILES[str(SOURCE)]},'counts':counts,'total':len(checks),'checks':checks,'checked_files':FILES,
 'fictional_roots_rebound_to_true_in_memory_hashes':True,'actual_metadata_records_read_only_as_authorized':True,'actual_payload_or_archive_read':False,'actual_process_resource_lock_or_job':False,'main_executed':False,'proof_acceptance':False,'full_port_complete':False}
for path,digest in FILES.items():assert hashlib.sha256(Path(path).read_bytes()).hexdigest()==digest,path
with (P/'independent-results.json').open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'counts':counts,'total':len(checks),'source_only':True,'actual_payload_or_archive_read':False,'proof_acceptance':False,'full_port_complete':False}))
