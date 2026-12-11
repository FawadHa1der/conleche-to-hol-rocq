"""Bounded failure metadata preservation; not a whole-tree archive or proof acceptance."""
import datetime,hashlib,json,os,re,shlex,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';B=Path('/workspace/.proof-native/linux-persistent-string-promotion-v5');A=E/'persistent-string-promotion-actual-launch-v5';H=E/'persistent-string-promotion-v5-failure-root-metadata-v1';D=H/'retained';D.mkdir(exist_ok=False);checked={};copies={}
def raw(p,d=None):
    p=Path(p);before=p.lstat();assert stat.S_ISREG(before.st_mode)and before.st_nlink==1 and before.st_size<=64*2**20
    b=p.read_bytes();after=p.lstat();assert (before.st_ino,before.st_size,before.st_mtime_ns,before.st_ctime_ns)==(after.st_ino,after.st_size,after.st_mtime_ns,after.st_ctime_ns)
    s=hashlib.sha256(b).hexdigest();assert d is None or s==d,(str(p),s,d);checked[str(p)]=s;return b
def doc(p,d=None):return json.loads(raw(p,d))
def capture(p,name,d=None):
    b=raw(p,d);target=D/name;target.parent.mkdir(parents=True,exist_ok=True)
    with target.open('xb')as f:f.write(b);f.flush();os.fsync(f.fileno())
    copies[str(p)]={'path':str(target),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)};return b
def same(a,b):return json.dumps(a,sort_keys=True,allow_nan=False)==json.dumps(b,sort_keys=True,allow_nan=False)
def save(p,v):
    b=(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();p.open('xb').write(b);return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
collection_path=E/'persistent-string-promotion-gate-materialization-root-launch-v5/guard-tool-terminal-collection.json';collection=json.loads(capture(collection_path,'control/tool-terminal-collection.json'))
assert set(collection)==set('schema recorded_utc session_id tool arguments tool_result start collections direct_tool_terminal_collected proof_acceptance full_port_complete'.split())
assert collection['schema']=='persistent_string_promotion_recovery_actual_tool_terminal_collection_v1'and collection['direct_tool_terminal_collected']is True and collection['session_id']==73700
template=doc(E/'persistent-string-promotion-gate-materialization-source-v2/guard-command-template.json','a1108d21616e03893af9416609a269dc0a81425b1ae1f0885d35fc15decb7cc3');argv=list(template['argv']);assert argv[-1]is None;argv[-1]='63bd44c6076c7c7eb1bd6c34f2bde24fd34be806370c9ca7e6c1fe47517dfba5'
start=collection['start'];assert start['tool']=='exec_command'and start['arguments']['cmd']==shlex.join(argv)and start['arguments']['workdir']==str(R)
calls=[start,*collection['collections']];stdout='';last_time=None
for n,call in enumerate(calls):
    value=call['tool_result'];assert type(value['chunk_id'])is str and type(value['output'])is str;stdout+=value['output']
    if n:
        assert call['tool']=='write_stdin'and type(call['arguments']['session_id'])is int and call['arguments']['session_id']==73700 and call['arguments'].get('chars','')==''
        t=datetime.datetime.fromisoformat(call['recorded_utc']);assert last_time is None or last_time<=t;last_time=t
    if n<len(calls)-1:assert type(value['session_id'])is int and value['session_id']==73700 and 'exit_code'not in value
    else:assert type(value['exit_code'])is int and value['exit_code']==1 and 'session_id'not in value
for k in ('tool','arguments','tool_result'):assert same(collection[k],calls[-1][k])
assert last_time<=datetime.datetime.fromisoformat(collection['recorded_utc'])
for name in ('launch-start.json','preflight.json','outer-outcome.json'):capture(A/name,'outer/'+name)
terminal=doc(A/'outer-outcome.json');assert same(json.loads(stdout),terminal)and terminal['status']=='producer_failed'and terminal['outer_exit_code']==terminal['producer_exit_code']==1
order='schema started_utc finished_utc status outer_exit_code producer_exit_code outer_log command_argv expected_request_sha256 root_gate_path root_gate_sha256 proof_acceptance full_port_complete'.split();assert set(terminal)==set(order)and stdout==json.dumps({k:terminal[k]for k in order},allow_nan=False)+'\n'
assert terminal['root_gate_sha256']==argv[-1]and terminal['proof_acceptance']is False and terminal['full_port_complete']is False
log=capture(Path(terminal['outer_log']),'producer/outer.log').decode();markers=[(int(a),b,c)for a,b,c in re.findall(r'(?m)^(\d+)/694 ([A-Za-z0-9_]+): (\w+)\s*$',log)]
assert len(markers)==689 and markers[-1][0]==689
for name in ('partial-extension-result.json','request.json','source-plan.json','source-pins.json','identity.json','origin-index.json','coqdep.json'):capture(B/name,'producer/'+name)
partial=doc(B/'partial-extension-result.json');assert partial['status']=='not_passed'and partial['proof_acceptance']is False and partial['full_port_complete']is False and len(partial['commands'])==115
leaders=[];statuses={};parents=set()
for i,command in enumerate(partial['commands']):
    receipt=json.loads(capture(Path(command['receipt']),'receipts/%03d-%s.json'%(i,command['label']),command['receipt_sha256']))
    statuses[receipt['status']]=statuses.get(receipt['status'],0)+1;leaders.append(receipt['leader']);parents.add(receipt['leader']['ppid'])
    assert receipt['proof_acceptance']is False and receipt['full_port_complete']is False
assert len({x['pgrp']for x in leaders})==115
failed=partial['commands'][-1];assert failed['label']=='compile_AguaLArenaPoolCopy0'
failure_dir=Path(failed['receipt']).parent
for p in sorted(failure_dir.iterdir()):assert p.is_file();capture(p,'failed-attempt/'+p.name)
capture(B/'AguaLArenaPoolCopy0.v','failed-source/AguaLArenaPoolCopy0.v','31b28fa5d3ce18ed663188c376c601727b74afc568075b0997d8c0092a0dc280')
failed_receipt=doc(failure_dir/'receipt.json');assert failed_receipt['status']=='resource_stopped' and failed_receipt['failure']=='RuntimeError: wall time cap' and failed_receipt['exit_code']==-15
assert failed_receipt['policy']['timeout_seconds']==300 and 300<=failed_receipt['elapsed_seconds']<305
assert [v[0]for v in markers]==list(range(1,690)) and sum(v[2]=='reused_partial_certificate'for v in markers)==577 and sum(v[2]=='compiled'for v in markers)==112
assert markers[-2:]==[(688,'AguaLArenaPoolCopy0Loop','compiled'),(689,'AguaLArenaPoolCopy0Memory','compiled')]
assert not any('audit'in c['label']for c in partial['commands'])
raw(Path(__file__).resolve())
record={'schema':'persistent_string_promotion_v5_failure_root_metadata_disposition_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'actual_tool_session':73700,'actual_tool_terminal_collected':True,'actual_tool_terminal_exit_code':1,'exact_reviewed_guard_dispatch_and_all_actual_returns_verified':True,'outer_status':'producer_failed','compile_markers':689,'reuse_markers':sum(v[2]=='reused_partial_certificate'for v in markers),'fresh_compile_markers':sum(v[2]=='compiled'for v in markers),'required_modules':694,'command_receipt_count':115,'receipt_status_counts':statuses,'failed_module':'AguaLArenaPoolCopy0','failed_source_line':None,'failure':'RuntimeError: wall time cap','failure_kind':'supervised_compile_wall_time_cap_no_diagnostic_tactic_location','failure_receipt':{'path':str(failure_dir/'receipt.json'),'sha256':checked[str(failure_dir/'receipt.json')]},'elapsed_seconds':failed_receipt['elapsed_seconds'],'sampled_peak_group_rss_bytes':failed_receipt['sampled_peak_group_rss_bytes'],'minimum_headroom_bytes':failed_receipt['minimum_headroom_bytes'],'stop_action':failed_receipt['stop_action'],'observed_command_parent_pids':sorted(parents),'checked_files':checked,'retained_copies':copies,'whole_failed_generation_archived':False,'complete_control_union_accepted':False,'fresh_current_absence_observed':False,'kernel_audit_performed':False,'failed_generation_reusable_or_accepted':False,'proof_acceptance':False,'full_port_complete':False}
result=save(C/'persistent-string-promotion-v5-failure-root-metadata-disposition-v1.json',record);print(json.dumps({'root_disposition':result,'retained_files':len(copies),'command_receipts':115,'compile_markers':689,'receipt_status_counts':statuses,'observed_command_parent_pids':sorted(parents),'whole_generation_archived':False,'full_port_complete':False}))
