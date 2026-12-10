"""Pure structural fixtures. All future metadata and process rows are fictional.

FakeSnapshot intentionally supplies its objects without reading files. It checks
reference SHA labels, not real hash preimages. Actual hashing/provider identity
is outside these semantic fixtures. Neither main nor a runtime helper executes.
"""
from pathlib import Path
import ast, copy, datetime, hashlib, json, sys, math

C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
SOURCE=C/'evidence/guard-hol-remaining100-completed-audit-v3.py'
OUT=C/'evidence/hol-remaining100-completed-audit-source-v3/pure-tests-final-corrected'

text=SOURCE.read_text(); tree=ast.parse(text)
names={'require','integer','timestamp','missing_collection_timestamp','false_flags','leader','identity_key','parse_observation','exact',
       'validate_absence','validate_missing_collection','validate_peer','verify_receipt',
       'verify_later_jobs','validate_recovery','validate_activation'}
nodes=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in names]
env={'Path':Path,'datetime':datetime,'re':__import__('re'),'__file__':str(SOURCE)}
for n in tree.body:
    if isinstance(n,(ast.Assign,ast.AnnAssign)):
        exec(compile(ast.Module(body=[n],type_ignores=[]),str(SOURCE),'exec'),env)
exec(compile(ast.Module(body=nodes,type_ignores=[]),str(SOURCE),'exec'),env)

def same(a,b):
    if type(a)is not type(b):return False
    if type(a)is dict:return a.keys()==b.keys() and all(same(a[k],b[k])for k in a)
    if type(a)is list:return len(a)==len(b) and all(same(x,y)for x,y in zip(a,b))
    return a==b

def strict(raw):
    def pairs(items):
        d={}
        for k,v in items:
            if k in d:raise ValueError('duplicate')
            d[k]=v
        return d
    def number(s):
        x=float(s)
        if not __import__('math').isfinite(x):raise ValueError('nonfinite')
        return x
    return json.loads(raw,object_pairs_hook=pairs,parse_float=number,
                      parse_constant=lambda s:(_ for _ in ()).throw(ValueError('nonfinite')))

class FakeSnapshot:
    def __init__(self):self.objects={};self.hashes={};self.reads=[]
    def put(self,path,value,digest=None):
        path=str(path)
        digest=digest or hashlib.sha256(json.dumps(value,sort_keys=True).encode()).hexdigest()
        self.objects[path]=value;self.hashes[path]=digest
        return {'path':path,'sha256':digest}
    def json(self,path,digest):
        path=str(path);self.file(path,digest);return self.objects[path]
    def file(self,path,digest):
        path=str(path)
        if self.hashes.get(path)!=digest:raise ValueError('fictional pin mismatch '+path)
        self.reads.append(path)

def ref(snapshot,r,expected=None):
    if type(r)is not dict or set(r)!={'path','sha256'}:raise ValueError('descriptor fields')
    p=Path(r['path'])
    if not p.is_absolute() or str(p)!=r['path'] or '..'in p.parts:raise ValueError('path')
    if expected is not None and str(expected)!=r['path']:raise ValueError('selected path')
    return snapshot.json(r['path'],r['sha256'])

env['reference']=ref
def tm(hour,minute=0):return f'2026-12-04T{hour:02}:{minute:02}:00+00:00'
def leader(n):return {'pid':n,'pgrp':n,'ppid':999,'start_ticks':100+n,'rss_bytes':1000,'state':'S'}
def observation():
    fields=['0']*50;fields[0]='S';fields[1]='1';fields[2]='999999';fields[3]='999999';fields[19]='1'
    return {'pid':999999,'pgrp':999999,'start_ticks':1,'state':'S','raw_stat':'999999 (fictional) '+' '.join(fields)+'\n'}
FLAGS={'proof_acceptance':False,'full_port_complete':False}
def absence(leaders,start,end,schema):
    return {'schema':schema,'leaders':copy.deepcopy(leaders),'groups':sorted(x['pgrp']for x in leaders),
            'observations':[observation()],'members':[],'errors':[],'disappeared':[],
            'started_utc':start,'finished_utc':end,**FLAGS}

def fixture():
    s=FakeSnapshot(); paths={}
    source_pins={str(env['CLOUD']/(n+'.py')):h for n,h in env['PURE_PINS'].items()}
    s.hashes.update(source_pins);s.hashes[str(env['PRODUCER_LAUNCHER'])]=env['PRODUCER_LAUNCHER_SHA']
    plan={'launch_argv':['fictional-producer'],'recipe':[{'label':f'job-{i}','command':['fictional-compiler',str(i)]}for i in range(106)]}
    plan_ref=s.put(env['PRODUCER_PLAN'],plan,env['PLAN_SHA'])
    base_leaders=[leader(i+1)for i in range(124)]
    old_ref=s.put('/fictional/base-absence',{'leaders':base_leaders})
    s.put(env['BASE_GATE'],{'issued_utc':tm(0),'fresh_root_absence':old_ref,
                          'intervening_jobs':[{'launcher_pid':222775},{'launcher_pid':225409},{'launcher_pid':226892}]},env['BASE_GATE_SHA'])
    start={'schema':'hol_remaining100_actual_outer_session_start_v6','tool':'exec_command',
           'tool_result':{'session_id':42729},**FLAGS}
    start_ref=s.put(env['ORIGINAL_SESSION_START'],start);paths['start']=start_ref['path']
    missing={'schema':'hol_remaining100_reconnect_tool_observations_v1','recorded_utc':'2026-12-04 03:00:00 UTC','original_session_id':42729,
             'session_retrieval':{'tool':'write_stdin','arguments':{'session_id':42729,'chars':'','yield_time_ms':1000,'max_output_tokens':2000},
                                  'result':{'status':'rejected','reason':'write_stdin failed: Unknown process id 42729'}},
             'workspace_check':{},'resource_and_retained_status_check':{},'direct_tool_terminal_collected':False,
             'parent_exit_reobserved':False,**FLAGS}
    missing_ref=s.put(env['MISSING_COLLECTION'],missing);paths['missing']=missing_ref['path']
    outcome={'schema':'hol_remaining100_actual_outer_outcome_v6','outer_exit_code':0,'producer_exit_code':0,
             'status':'producer_exited_zero_not_proof_accepted','producer_plan_sha256':env['PLAN_SHA'],
             'command_argv':plan['launch_argv'],'root_gate_path':str(env['BASE_GATE']),'root_gate_sha256':env['BASE_GATE_SHA'],
             'started_utc':tm(1),'finished_utc':tm(2),**FLAGS}
    outcome_ref=s.put(env['PERSISTED_OUTCOME'],outcome);paths['outcome']=outcome_ref['path']
    refs=[];entries=[];all_leaders=list(base_leaders);metadata_rows=[]
    for i,row in enumerate(plan['recipe']):
        attempt=env['EVIDENCE']/f'fictional-{i}'
        receipt={'schema':1,'runner_sha256':env['RUNNER_SHA'],'scope':'command execution evidence only',
                 'exit_code':0,'status':'command_passed_not_proof_accepted','failure':None,
                 'started_utc':tm(1),'finished_utc':tm(2),'command':row['command'],'leader':leader(1000+i),**FLAGS}
        receipt_ref=s.put(attempt/'receipt.json',receipt);refs.append(receipt_ref);all_leaders.append(receipt['leader'])
        entries.append({'attempt':str(attempt),'receipt_sha256':receipt_ref['sha256'],'label':row['label'],'command':row['command']})
        metadata_rows.append({**receipt_ref,'label':row['label'],**{k:receipt[k]for k in ('command','leader','started_utc','finished_utc','status','exit_code')}})
    lower={'schema':'hol_remaining100_root_recorded_command_lower_bound_v1','session_id':42729,
           'actual_recorded_commands_at_least':8,'command_receipts':[copy.deepcopy(r)for r in metadata_rows[:8]],
           'partial_observation_not_terminal_collection_or_complete_receipt_list':True,
           'precommand_zero_receipt_description_incompatible_with_observed_history':True,**FLAGS}
    lower_ref=s.put(env['LOWER'],lower,env['LOWER_SHA'])
    ledger_ref=s.put(env['BUILD']/'remaining100-ledger.json',{'fictional':True})
    result={'status':'fresh_remaining100_exact516_exports_and_state_extension_passed','plan_sha256':env['PLAN_SHA'],
            'port_proof_acceptance':False,'full_port_complete':False,'ledger_sha256':ledger_ref['sha256'],'commands':entries}
    result_ref=s.put(env['BUILD']/'remaining100-result.json',result);paths['result']=result_ref['path']
    input_refs={r['path']:r['sha256']for r in [*refs,start_ref,missing_ref,outcome_ref,plan_ref,lower_ref,ledger_ref,result_ref]}
    input_refs[str(env['PRODUCER_LAUNCHER'])]=env['PRODUCER_LAUNCHER_SHA']
    metadata={'schema':'hol_remaining100_root_metadata_observation_v1','issuer':'root','recorded_utc':tm(3,10),
              'scope':'retained_metadata_after_lost_tool_session_only','direct_tool_terminal_collected':False,
              'parent_exit_reobserved':False,'all106_receipts_complete':True,'known8_exact_subset':True,
              'receipt_file_membership_complete':True,'all_inputs_reread_unchanged':True,
              'expected_command_count':106,'actual_command_count':106,'input_refs':input_refs,'input_observations':{},
              'ordered_command_receipts':metadata_rows,'producer_result':result_ref,'producer_ledger':ledger_ref,
              'outer_outcome':outcome_ref,'known_lower_bound':lower_ref,**FLAGS}
    metadata_ref=s.put('/fictional/metadata',metadata);paths['metadata']=metadata_ref['path']
    peer={'schema':'hol_remaining100_independent_recovery_review_v1','reviewer':'independent','recorded_utc':tm(3,20),
          'source_review_passed':True,'blocking_findings':[],'checked_files':{**input_refs,metadata_ref['path']:metadata_ref['sha256']},
          'root_metadata_observation':metadata_ref,'direct_tool_terminal_collected':False,'parent_exit_reobserved':False,
          'admission_scope':env['ADMISSION_SCOPE'],'all106_receipts_metadata_verified':True,'known8_metadata_verified':True,
          'receipt_metadata_not_independent_command_reexecution':True,**FLAGS}
    peer_ref=s.put('/fictional/peer',peer);paths['peer']=peer_ref['path']
    absence_ref=s.put('/fictional/recovery-absence',absence(all_leaders,tm(3,21),tm(3,21),'hol_remaining100_recovered_root_absence_v1'));paths['absence']=absence_ref['path']
    certificate={'schema':'hol_remaining100_root_recovered_session_v1','issuer':'root','session_id':42729,'recorded_utc':tm(3,22),
        'original_session_start':start_ref,'missing_session_collection':missing_ref,'persisted_outer_outcome':outcome_ref,
        'source_launcher':{'path':str(env['PRODUCER_LAUNCHER']),'sha256':env['PRODUCER_LAUNCHER_SHA']},'producer_plan':plan_ref,
        'producer_result':result_ref,'producer_ledger':ledger_ref,'receipt_refs':refs,'known_lower_bound':lower_ref,
        'root_metadata_observation':metadata_ref,'independent_recovery_review':peer_ref,'fresh_absence':absence_ref,
        'direct_tool_terminal_collected':False,'parent_exit_reobserved':False,'all_recorded_commands_terminal':True,
        'receipt_exit_codes_all_zero':True,'admission_scope':env['ADMISSION_SCOPE'],'all_later_jobs_listed':True,'later_jobs':[],
        'all_known_launcher_pids':[230419,222775,225409,226892],**FLAGS}
    cert_ref=s.put(env['RECOVERY_CERTIFICATE'],certificate);paths['certificate']=cert_ref['path']
    guard_ref={'path':str(SOURCE),'sha256':'a'*64};s.hashes[str(SOURCE)]='a'*64
    recipe={'schema':'hol_remaining100_completed_audit_launch_recipe_v3','execution_authorization':False,'launchable':False,
            'resource_policy':env['POLICY'],'report':str(env['REPORT']),'guard':guard_ref}
    recipe_ref=s.put(env['RECIPE'],recipe);paths['recipe']=recipe_ref['path']
    review={'schema':'hol_remaining100_completed_audit_root_source_review_v3','source_review_passed':True,'blocking_findings':[],
            'execution_authorization':False,'checked_files':{**source_pins,guard_ref['path']:guard_ref['sha256'],recipe_ref['path']:recipe_ref['sha256']},**FLAGS}
    review_ref=s.put('/fictional/source-review',review);paths['source_review']=review_ref['path']
    final_abs=s.put('/fictional/final-absence',absence(all_leaders,tm(3,23),tm(3,23),'hol_remaining100_completed_audit_root_absence_v3'));paths['final_absence']=final_abs['path']
    activation={'schema':'hol_remaining100_completed_audit_root_activation_v3','issuer':'root','one_shot':True,
        'serial_slot_assigned':True,'all_jobs_since_recovery_listed':True,'issued_utc':tm(3,24),'recipe':recipe_ref,'guard':guard_ref,
        'root_source_review':review_ref,'recovery_certificate':cert_ref,'baseline_activation':{'path':str(env['BASE_GATE']),'sha256':env['BASE_GATE_SHA']},
        'producer_plan':plan_ref,'fresh_absence':final_abs,'resource_policy':env['POLICY'],'report':str(env['REPORT']),**FLAGS}
    return s,activation,paths

results=[]
blocked=[]
BLOCK=True
def audit(event,args):
    if BLOCK and (event in ('open','os.listdir','os.scandir','subprocess.Popen','os.system') or event.startswith('socket.')):
        blocked.append(event);raise RuntimeError('prohibited actual access during pure validation: '+event)
sys.addaudithook(audit)
def case(name,mutate=lambda s,a,p:None,expected=True):
    s,a,p=fixture();mutate(s,a,p)
    try:
        env['validate_activation'](s,a,same,strict,datetime.datetime.fromisoformat(tm(3,24))+datetime.timedelta(seconds=1))
        accepted=True;error=None
    except Exception as e:accepted=False;error=type(e).__name__+': '+str(e)
    results.append({'name':name,'expected_accept':expected,'actual_accept':accepted,'pass':accepted==expected,'error':error})

case('complete fictional recovered chain')
for key in list(fixture()[1]):case('activation missing '+key,lambda s,a,p,k=key:a.pop(k),False)
for label in ['certificate','peer','missing']:
    s,a,p=fixture()
    for key in list(s.objects[p[label]]):
        case(label+' missing '+key,lambda s,a,p,k=key,l=label:s.objects[p[l]].pop(k),False)
for label,field,val in [
    ('certificate','session_id',True),('certificate','direct_tool_terminal_collected',True),
    ('certificate','parent_exit_reobserved',True),('certificate','all_recorded_commands_terminal',False),
    ('certificate','receipt_exit_codes_all_zero',False),('certificate','all_later_jobs_listed',False),
    ('certificate','admission_scope','compiler_launch'),('certificate','receipt_refs',[]),
    ('certificate','all_known_launcher_pids',[230419]),('certificate','all_known_launcher_pids',[230419,230419]),
    ('certificate','recorded_utc',tm(3,19)),('peer','reviewer','root'),('peer','source_review_passed',False),
    ('peer','blocking_findings',['not complete']),('peer','all106_receipts_metadata_verified',False),
    ('peer','known8_metadata_verified',False),('peer','receipt_metadata_not_independent_command_reexecution',False),
    ('peer','direct_tool_terminal_collected',True),('peer','parent_exit_reobserved',True),
    ('peer','admission_scope','full proof acceptance'),('peer','recorded_utc',tm(2)),
    ('metadata','actual_command_count',105),('metadata','expected_command_count',True),
    ('metadata','all106_receipts_complete',False),('metadata','known8_exact_subset',False),
    ('metadata','receipt_file_membership_complete',False),('metadata','all_inputs_reread_unchanged',False),
    ('metadata','direct_tool_terminal_collected',True),('metadata','parent_exit_reobserved',True),
    ('outcome','outer_exit_code',True),('outcome','producer_exit_code',1),('outcome','status','accepted'),
    ('result','status','failed'),('result','port_proof_acceptance',True),('source_review','execution_authorization',True)]:
    case(label+' changed '+field,lambda s,a,p,l=label,k=field,v=val:s.objects[p[l]].__setitem__(k,v),False)
for i in [0,7,8,52,105]:
    case('receipt '+str(i)+' command mismatch',lambda s,a,p,i=i:s.objects[s.objects[p['certificate']]['receipt_refs'][i]['path']].__setitem__('command',['changed']),False)
    case('receipt '+str(i)+' nonzero',lambda s,a,p,i=i:s.objects[s.objects[p['certificate']]['receipt_refs'][i]['path']].__setitem__('exit_code',1),False)
for i in range(8):
    case('known receipt '+str(i)+' leader mismatch',lambda s,a,p,i=i:s.objects[str(env['LOWER'])]['command_receipts'][i]['leader'].__setitem__('start_ticks',-1),False)
for label in ['absence','final_absence']:
    for field,val in [('members',[{}]),('errors',[{}]),('disappeared',[999]),('observations',[]),('leaders',[]),('groups',[])]:
        case(label+' incomplete '+field,lambda s,a,p,l=label,k=field,v=val:s.objects[p[l]].__setitem__(k,v),False)
case('unsupported later zero-command job',lambda s,a,p:s.objects[p['certificate']]['later_jobs'].append({'session_id':123}),False)
case('missing collection replaced with exit0',lambda s,a,p:s.objects[p['missing']]['session_retrieval'].__setitem__('result',{'exit_code':0}),False)
case('metadata input omitted by peer',lambda s,a,p:s.objects[p['peer']]['checked_files'].pop(next(iter(s.objects[p['metadata']]['input_refs']))),False)
case('metadata receipt ordering changed',lambda s,a,p:s.objects[p['metadata']]['ordered_command_receipts'].reverse(),False)
case('stale activation',lambda s,a,p:a.__setitem__('issued_utc',tm(3,20)),False)
case('future activation',lambda s,a,p:a.__setitem__('issued_utc',tm(3,25)),False)
case('policy cap increased',lambda s,a,p:a.__setitem__('resource_policy',{**env['POLICY'],'rss_cap_bytes':4*1024**3}),False)
case('unknown certificate field',lambda s,a,p:s.objects[p['certificate']].__setitem__('accepted',True),False)
case('unknown peer field',lambda s,a,p:s.objects[p['peer']].__setitem__('compiler_allowed',True),False)

def later(s,a,p,code=0):
    cert=s.objects[p['certificate']]
    rec={'schema':1,'runner_sha256':env['RUNNER_SHA'],'scope':'command execution evidence only',
         'exit_code':code,'status':'command_passed_not_proof_accepted'if code==0 else'command_failed',
         'failure':None if code==0 else'fictional failure','started_utc':tm(2,1),'finished_utc':tm(2,2),
         'command':['fictional-later'],'leader':leader(123456),**FLAGS}
    rec_ref=s.put('/fictional/later/receipt.json',rec)
    out={'started_utc':tm(2,1),'finished_utc':tm(2,2),'outer_exit_code':code,**FLAGS}
    out_ref=s.put('/fictional/later/outcome.json',out)
    collection={'tool':'write_stdin','session_id':98765,'arguments':{'session_id':98765},
                'tool_result':{'exit_code':code,'chunk_id':'fictional','wall_time_seconds':0.1,'output':json.dumps(out)},
                'recorded_utc':tm(2,3),**FLAGS}
    col_ref=s.put('/fictional/later/collection.json',collection)
    start_ref=s.put('/fictional/later/start.json',{'launcher_pid':123457,**FLAGS})
    cert['later_jobs']=[{'session_id':98765,'collection':col_ref,'outcome':out_ref,'launch_start':start_ref,
                        'receipt_refs':[rec_ref],'all_command_receipts_listed':True,'unrecorded_child_group_identity':False}]
    cert['all_known_launcher_pids'].append(123457)
    for label in ['absence','final_absence']:
        d=s.objects[p[label]];d['leaders'].append(rec['leader']);d['groups'].append(rec['leader']['pgrp']);d['groups'].sort()
case('complete later successful job',lambda s,a,p:later(s,a,p))
case('complete later failed job',lambda s,a,p:later(s,a,p,1))
def later_mutate(s,a,p,key,value):
    later(s,a,p);s.objects['/fictional/later/collection.json']['tool_result'][key]=value
for key,value in [('exit_code',True),('output','{}'),('chunk_id',''),('wall_time_seconds',float('inf'))]:
    case('later terminal changed '+key,lambda s,a,p,k=key,v=value:later_mutate(s,a,p,k,v),False)
for key in ['command','leader','started_utc','finished_utc']:
    def mutate(s,a,p,k=key):
        d=s.objects[str(env['LOWER'])]['command_receipts'][7]
        d[k]=['wrong']if k=='command'else(leader(11111)if k=='leader'else tm(0))
    case('known lower-bound '+key+' substituted',mutate,False)
case('raw absence process mismatch',lambda s,a,p:s.objects[p['final_absence']]['observations'][0].__setitem__('start_ticks',True),False)
case('duplicate producer receipt ref',lambda s,a,p:s.objects[p['certificate']]['receipt_refs'].__setitem__(105,s.objects[p['certificate']]['receipt_refs'][0]),False)
case('metadata count as float',lambda s,a,p:s.objects[p['metadata']].__setitem__('actual_command_count',106.0),False)
case('peer pin digest corrupted',lambda s,a,p:s.objects[p['peer']]['checked_files'].__setitem__(str(env['PRODUCER_PLAN']),'0'*64),False)
case('post-certificate final absence stale',lambda s,a,p:s.objects[p['final_absence']].__setitem__('started_utc',tm(3,20)),False)

BLOCK=False
OUT.mkdir(exist_ok=False)
report={'schema':'hol_remaining100_completed_audit_guard_pure_semantics_v2','source_sha256':hashlib.sha256(text.encode()).hexdigest(),
        'cases':len(results),'passed':sum(r['pass']for r in results),'positive':sum(r['expected_accept']for r in results),
        'negative':sum(not r['expected_accept']for r in results),'results':results,
        'all_runtime_objects_fictional':True,'fake_snapshot_not_actual_hash_authentication':True,
        'main_or_runtime_helper_executed':False,'actual_artifact_process_lock_reads':False,'prohibited_access_attempts':blocked,
        'proof_acceptance':False,'full_port_complete':False}
(OUT/'result.json').open('x').write(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({k:report[k]for k in ('cases','passed','positive','negative','source_sha256')}))
if report['passed']!=report['cases']:raise SystemExit(1)
