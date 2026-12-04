"""Pure extra HOL V6 tests: fictional124-group terminal chain and source pins."""
import ast,copy,datetime,hashlib,json,math,os,re,stat,sys,tempfile
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');R=C.parent.parent
OUT=C/'evidence/hol-remaining100-outer-independent-source-v6'
SOURCE=C/'evidence/launch-hol-remaining100-actual-v6.py'
def require(x,m):
    if not x:raise ValueError(m)
def forbidden(event,args):
    if event in ('subprocess.Popen','os.system','os.fork','fcntl.flock'):raise AssertionError('actual process/lock forbidden')
    if event=='open'and isinstance(args[0],(str,bytes)):
        p=os.fsdecode(args[0])
        if p.startswith(('/workspace/.proof-native','/workspace/.proof-linux','/proc/')):raise AssertionError('external live read forbidden '+p)
sys.addaudithook(forbidden)
pins={};identities={}
def bind(p,h=None):
    p=Path(p);require(p.is_relative_to(R)and p.resolve().is_relative_to(R),'repository inputs only');s=p.stat();b=p.read_bytes();got=hashlib.sha256(b).hexdigest();require(h is None or got==h,'changed input '+str(p));after=p.stat();ident=lambda x:[x.st_dev,x.st_ino,x.st_mode,x.st_nlink,x.st_size,x.st_mtime_ns,x.st_ctime_ns]
    require(ident(s)==ident(after),'changed identity');pins[str(p)]=got;identities[str(p)]=ident(s);return b
def read(p,h=None):return json.loads(bind(p,h))
def save(n,d):
    with (OUT/n).open('x')as f:json.dump(d,f,indent=2,sort_keys=True);f.write('\n')
freeze=read(C/'evidence/hol-remaining100-outer-source-v6/source-freeze.json','ca0f88004b24c0bc68d19562e906d3c047ab97012393777298a1e4e1b5b19efb')
for p,h in freeze['files'].items():bind(p,h)
plan=read(C/'remaining100-outer-launch-candidate-v6.json','e2c56629b3509dfe79ed9bd4a89fedfac4af8da3174e80ee9551bc6b57df87b2')
for p,h in plan['source_pins'].items():bind(p,h)
root=read(plan['root_review']['path'],plan['root_review']['sha256'])
for p,h in root['checked_files'].items():bind(p,h)
producer=read(C/'remaining100-linux-plan-v3.json',plan['producer_plan_sha256'])
for p,h in producer['source_and_helper_pins'].items():bind(p,h)
old=read(C/'remaining100-outer-launch-candidate-v5.json')
require(plan['resource_policy']==old['resource_policy'],'unchanged resource policy')
require(plan['argv']==producer['launch_argv']and producer['source_count']==100 and producer['expected_export_count']==516 and producer['command_count']==106,'exact V3 HOL recipe')
require(root['source_review_passed']is True and root['checked_inputs']==187,'root source clearance')
require(plan['root_gate_contract']['required_intervening_sessions']==[12663,27377],'known sessions')
for flag in ('authorized','ready','actual_job_started','actual_preflight_observed','proof_acceptance','full_port_complete'):require(plan[flag]is False,'source-only flag')
# Execute only the existing harness's source/metadata/fake Snapshot setup, before its cases.
# This does not import the launcher, its runtime helpers, or any producer.
harness=C/'evidence/hol-remaining100-outer-source-v6/test-gates-v1.py';text=bind(harness).decode();cut=text.index('\ncases=[]')
env={'__name__':'fixture_setup_only','__file__':str(harness)};exec(compile(text[:cut],str(harness),'exec'),env)
ns=env['ns'];FakeSnapshot=env['FakeSnapshot'];records=env['records'];previous=ns['predecessors'](FakeSnapshot(),plan)
require(len(previous['leaders'])==82,'82group baseline');cases=[]
def good(label,fn):result=fn();cases.append({'case':label,'passed':True});return result
def bad(label,fn):
    try:fn()
    except (ValueError,TypeError,KeyError,FileNotFoundError):cases.append({'case':label,'refused':True});return
    raise ValueError('accepted negative '+label)
with tempfile.TemporaryDirectory(prefix='f7peer-holV6-fictional-',dir=C/'evidence')as temp:
    base=Path(temp);gatepath=base/'NOT-ACTUAL-AUTHORITY.fixture';gatepath.write_text('fictional only\n')
    desc=lambda p:{'path':str(p),'sha256':'a'*64};jobs=[];extra=[]
    for ix,(session,count)in enumerate([(12663,1),(27377,40),(2664,1)]):
        c=base/f'collection-{session}';o=base/f'outcome-{session}';refs=[]
        for j in range(count):
            r=base/f'receipt-{session}-{j}';receipt=copy.deepcopy(records[plan['predecessors']['audit38403']['receipt']]);pid=970000+100*ix+j
            receipt['leader'].update(pid=pid,pgrp=pid,ppid=969999,start_ticks=10000+100*ix+j)
            receipt.update(started_utc=f'2026-12-04T11:0{ix*2}:01Z',finished_utc=f'2026-12-04T11:0{ix*2}:59Z')
            records[str(r)]=receipt;refs.append(desc(r));extra.append(receipt['leader'])
        outcome={'schema':'FICTIONAL_outcome','started_utc':f'2026-12-04T11:0{ix*2}:00Z','finished_utc':f'2026-12-04T11:0{ix*2+1}:00Z','outer_exit_code':0,'proof_acceptance':False,'full_port_complete':False}
        collection={'schema':'FICTIONAL_collection','session_id':session,'arguments':{'session_id':session},'tool':'write_stdin','tool_result':{'exit_code':0,'chunk_id':'fictional','wall_time_seconds':0.1,'output':json.dumps(outcome)},'recorded_utc':f'2026-12-04T11:0{ix*2+1}:01Z','proof_acceptance':False,'full_port_complete':False}
        records.update({str(c):collection,str(o):outcome});jobs.append({'session_id':session,'collection':desc(c),'outcome':desc(o),'collection_schema':collection['schema'],'outcome_schema':outcome['schema'],'exit_code':0,'receipt_refs':refs,'unrecorded_child_group_identity':False,'launcher_pid':980000+ix,'all_command_receipts_listed':True})
    ap=base/'absence';absence=copy.deepcopy(records[plan['predecessors']['execute53314']['absence']]);absence.update(schema='hol_remaining100_root_one_shot_absence_v1',started_utc='2026-12-04T11:06:00Z',finished_utc='2026-12-04T11:06:01Z',leaders=previous['leaders']+extra);absence['groups']=sorted(r['pgrp']for r in absence['leaders']);require(len(absence['groups'])==124,'fictional124group fixture')
    g={'schema':'hol_remaining100_root_one_shot_schedule_v1','issuer':'root','one_shot':True,'serial_slot_assigned':True,'all_intervening_jobs_listed':True,'issued_utc':'2026-12-04T11:06:02Z','plan':{'path':str(ns['PLAN']),'sha256':ns['PLAN_SHA']},'launcher':{'path':str(SOURCE),'sha256':hashlib.sha256(bind(SOURCE)).hexdigest()},'producer_plan':{'path':str(C/'remaining100-linux-plan-v3.json'),'sha256':plan['producer_plan_sha256']},'command_argv':plan['argv'],'resource_policy':plan['resource_policy'],'destinations':{'build':str(ns['BUILD']),'evidence':str(ns['EVIDENCE']),'log':str(ns['LOG']),'outer_evidence':str(ns['OUT'])},'baseline_execute_absence':{'path':plan['predecessors']['execute53314']['absence'],'sha256':plan['predecessors']['execute53314']['pins'][plan['predecessors']['execute53314']['absence']]},'intervening_jobs':jobs,'fresh_root_absence':desc(ap),'proof_acceptance':False,'full_port_complete':False}
    records.update({str(gatepath):g,str(ap):absence})
    def call(rows=None,p=str(gatepath)):return ns['root_scheduling_gate'](FakeSnapshot(records if rows is None else rows),plan,p,'a'*64,previous)
    result=good('fictional124groups_including40commands_and_later_preservation',call);require(len(result['leaders'])==124,'returned full union')
    def mutate(label,path,keys,value):
        rows=copy.deepcopy(records);target=rows[str(path)]
        for k in keys[:-1]:target=target[k]
        target[keys[-1]]=value;bad(label,lambda:call(rows))
    mutate('omit_one_of40_receipts',gatepath,['intervening_jobs',1,'receipt_refs'],jobs[1]['receipt_refs'][:-1])
    mutate('omit_latest_preservation_job_with_complete_absence',gatepath,['intervening_jobs'],jobs[:-1])
    mutate('omit_latest_group_from_absence',ap,['leaders'],absence['leaders'][:-1])
    mutate('duplicate_later_receipt',gatepath,['intervening_jobs',1,'receipt_refs'],jobs[1]['receipt_refs']+[jobs[1]['receipt_refs'][0]])
    mutate('reverse_later_jobs',gatepath,['intervening_jobs'],list(reversed(jobs)))
    mutate('root_enumeration_not_primitive_true',gatepath,['all_intervening_jobs_listed'],1)
    mutate('job_enumeration_not_primitive_true',gatepath,['intervening_jobs',2,'all_command_receipts_listed'],1)
    mutate('known_archive_receipts_removed',gatepath,['intervening_jobs',0,'receipt_refs'],[])
    cp=jobs[2]['collection']['path'];rp=jobs[1]['receipt_refs'][17]['path'];op=jobs[2]['outcome']['path']
    for label,keys,value in [('nonfinite_duration',['tool_result','wall_time_seconds'],float('nan')),('infinite_duration',['tool_result','wall_time_seconds'],float('inf')),('negative_duration',['tool_result','wall_time_seconds'],-1),('numeric_chunk',['tool_result','chunk_id'],1),('duplicate_stdout_json_keys',['tool_result','output'],'{"outer_exit_code":0,"outer_exit_code":0}'),('nonUTC_collection',['recorded_utc'],'2026-12-04T11:05:01+01:00')]:mutate(label,cp,keys,value)
    for label,keys,value in [('wrong_runner',['runner_sha256'],'0'*64),('negative_signal_exit',['exit_code'],-9),('bool_leader_start',['leader','start_ticks'],True),('nonleader_group',['leader','pgrp'],17),('impossible_RSS',['leader','rss_bytes'],-1),('extra_leader_field',['leader','unexpected'],1),('receipt_ends_after_outer',['finished_utc'],'2026-12-04T12:00:00Z'),('receipt_claims_acceptance',['proof_acceptance'],True)]:mutate(label,rp,keys,value)
    mutate('stale_root_absence_after_latest_collection',ap,['started_utc'],'2026-12-04T11:04:00Z')
    mutate('root_gate_before_latest_absence',gatepath,['issued_utc'],'2026-12-04T11:06:00Z')
    mutate('extra_root_gate_authority_field',gatepath,['automatic_retry'],True)
    # A genuinely pre-receipt later refusal is representable only when root says no group was recorded.
    rows=copy.deepcopy(records);job=rows[str(gatepath)]['intervening_jobs'][2];job.update(receipt_refs=[],unrecorded_child_group_identity=True)
    rows[str(ap)]['leaders']=rows[str(ap)]['leaders'][:-1];rows[str(ap)]['groups']=sorted(x['pgrp']for x in rows[str(ap)]['leaders'])
    good('fictional_future_pre_receipt_refusal_explicit_identity_absence',lambda:call(rows))
    # Current complete124 identity union must not be silently replaced by this lesser fixture.
    require(len(call()['leaders'])==124,'baseline fixture retained')
    alias=base/'late-alias';alias.symlink_to(gatepath);bad('direct_gate_alias_refused',lambda:call(p=str(alias)))
    hard=base/'extra-link';os.link(gatepath,hard);bad('gate_nlink2_refused',call);hard.unlink()
    bad('noncanonical_dot_spelling',lambda:call(p=str(base)+'/./'+gatepath.name))
    bad('noncanonical_parent_spelling',lambda:call(p=str(base)+'/../'+base.name+'/'+gatepath.name))
    # Ordinary timestamps are source-domain values; no operating system process lookup occurs.
    raw='999 (line\nwith ) parentheses) R '+' '.join(['0']*49)+'\n'
    good('fresh_parser_comm_newline_parenthesis',lambda:ns['parse_fresh_proc_stat']('999',raw))
    for label,name,value in [('pid_leading_zero','0999',raw),('malformed_unsigned_identity','999',raw.replace(' R 0 0',' R 0 -1',1)),('extra_blank_numeric_field','999',raw.replace(' R 0',' R  0',1)),('bad_state','999',raw.replace(') R ',') ? ',1))]:bad(label,lambda name=name,value=value:ns['parse_fresh_proc_stat'](name,value))
    good('candidate_recipe_source_metadata_unchanged',lambda:True)
# Pin and validate source equivalence without importing any launcher.
assembly=read(C/'evidence/hol-remaining100-outer-source-v6/assembly.json');newtree=ast.parse(bind(SOURCE).decode());functions=lambda t:{n.name:n for n in t.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
new=functions(newtree);oldh=functions(ast.parse(bind(assembly['old_hol']['path'],assembly['old_hol']['sha256']).decode()));oldp=functions(ast.parse(bind(assembly['promotion']['path'],assembly['promotion']['sha256']).decode()))
for name in assembly['hol_functions_identical']:require(ast.dump(new[name],include_attributes=False)==ast.dump(oldh[name],include_attributes=False),'HOL inherited '+name)
for name in assembly['promotion_functions_identical']:require(ast.dump(new[name],include_attributes=False)==ast.dump(oldp[name],include_attributes=False),'promotion inherited '+name)
for oldname,newname,source in [('parse_proc_stat','parse_fresh_proc_stat',oldh),('predecessors','predecessors_before_execute',oldp)]:
    n=copy.deepcopy(new[newname]);n.name=oldname;require(ast.dump(n,include_attributes=False)==ast.dump(source[oldname],include_attributes=False),'renamed function equivalence')
for oldp0 in list(pins):
    h=pins[oldp0];ident=identities[oldp0];bind(oldp0,h);require(identities[oldp0]==ident,'final source identity')
save('checked-inputs.json',pins);save('checked-identities.json',identities)
save('independent-results.json',{'schema':'hol_outer_v6_independent_source_cases_v1','source_sha256':pins[str(SOURCE)],'plan_sha256':pins[str(C/'remaining100-outer-launch-candidate-v6.json')],'checked_inputs':len(pins),'cases':cases,'positive':sum('passed'in c for c in cases),'negative':sum('refused'in c for c in cases),'old_historical_groups':82,'fictional_expanded_groups':124,'actual_later_sessions_observed':False,'actual_gate_created':False,'scope':'Fictional fixtures only; root must attest exact actual latest receipts/jobs, including2664 and every later job.','actual_launcher_import_or_execution':False,'actual_prefix_artifact_process_lock_archive_reads':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'positive':sum('passed'in c for c in cases),'negative':sum('refused'in c for c in cases),'checked_inputs':len(pins),'report_sha256':hashlib.sha256((OUT/'independent-results.json').read_bytes()).hexdigest()}))
