"""Bounded failure metadata preservation; not a whole-tree archive or proof acceptance."""
import datetime,hashlib,json,os,re,shlex,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';B=Path('/workspace/.proof-native/linux-persistent-string-promotion-v4');A=E/'persistent-string-promotion-actual-launch-v4';H=E/'persistent-string-promotion-v4-failure-root-metadata-v1';D=H/'retained';D.mkdir(exist_ok=False);checked={};copies={}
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
collection_path=E/'persistent-string-promotion-gate-materialization-root-launch-v1/guard-tool-terminal-collection.json';collection=json.loads(capture(collection_path,'control/tool-terminal-collection.json'))
assert set(collection)==set('schema recorded_utc session_id tool arguments tool_result start collections direct_tool_terminal_collected proof_acceptance full_port_complete'.split())
assert collection['schema']=='persistent_string_promotion_recovery_actual_tool_terminal_collection_v1'and collection['direct_tool_terminal_collected']is True and collection['session_id']==35992
template=doc(E/'persistent-string-promotion-gate-materialization-source-v1/guard-command-template.json','9a503df6d5db5c1e4ea3d55101b4962553df06f7f6f0fb543896663186946311');argv=list(template['argv']);assert argv[-1]is None;argv[-1]='307a413960ba7deea3921d0dbb7e58af36ca9379bdb27fe5b5578f6dfe6d65a3'
start=collection['start'];assert start['tool']=='exec_command'and start['arguments']['cmd']==shlex.join(argv)and start['arguments']['workdir']==str(R)
calls=[start,*collection['collections']];stdout='';last_time=None
for n,call in enumerate(calls):
    value=call['tool_result'];assert type(value['chunk_id'])is str and type(value['output'])is str;stdout+=value['output']
    if n:
        assert call['tool']=='write_stdin'and type(call['arguments']['session_id'])is int and call['arguments']['session_id']==35992 and call['arguments'].get('chars','')==''
        t=datetime.datetime.fromisoformat(call['recorded_utc']);assert last_time is None or last_time<=t;last_time=t
    if n<len(calls)-1:assert type(value['session_id'])is int and value['session_id']==35992 and 'exit_code'not in value
    else:assert type(value['exit_code'])is int and value['exit_code']==1 and 'session_id'not in value
for k in ('tool','arguments','tool_result'):assert same(collection[k],calls[-1][k])
assert last_time<=datetime.datetime.fromisoformat(collection['recorded_utc'])
for name in ('launch-start.json','preflight.json','outer-outcome.json'):capture(A/name,'outer/'+name)
terminal=doc(A/'outer-outcome.json');assert same(json.loads(stdout),terminal)and terminal['status']=='producer_failed'and terminal['outer_exit_code']==terminal['producer_exit_code']==1
order='schema started_utc finished_utc status outer_exit_code producer_exit_code outer_log command_argv expected_request_sha256 root_gate_path root_gate_sha256 proof_acceptance full_port_complete'.split();assert set(terminal)==set(order)and stdout==json.dumps({k:terminal[k]for k in order},allow_nan=False)+'\n'
assert terminal['root_gate_sha256']==argv[-1]and terminal['proof_acceptance']is False and terminal['full_port_complete']is False
log=capture(Path(terminal['outer_log']),'producer/outer.log').decode();markers=[(int(a),b,c)for a,b,c in re.findall(r'(?m)^(\d+)/694 ([A-Za-z0-9_]+): (\w+)\s*$',log)]
assert len(markers)==687 and markers[-1][0]==687
for name in ('partial-extension-result.json','request.json','source-plan.json','source-pins.json','identity.json','origin-index.json','coqdep.json'):capture(B/name,'producer/'+name)
partial=doc(B/'partial-extension-result.json');assert partial['status']=='not_passed'and partial['proof_acceptance']is False and partial['full_port_complete']is False and len(partial['commands'])==113
leaders=[];statuses={};parents=set()
for i,command in enumerate(partial['commands']):
    receipt=json.loads(capture(Path(command['receipt']),'receipts/%03d-%s.json'%(i,command['label']),command['receipt_sha256']))
    statuses[receipt['status']]=statuses.get(receipt['status'],0)+1;leaders.append(receipt['leader']);parents.add(receipt['leader']['ppid'])
    assert receipt['proof_acceptance']is False and receipt['full_port_complete']is False
assert len({x['pgrp']for x in leaders})==113
failed=partial['commands'][-1];assert failed['label']=='compile_AguaLArenaPoolCopy0Loop'
failure_dir=Path(failed['receipt']).parent
for p in sorted(failure_dir.iterdir()):assert p.is_file();capture(p,'failed-attempt/'+p.name)
capture(B/'AguaLArenaPoolCopy0Loop.v','failed-source/AguaLArenaPoolCopy0Loop.v','5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f')
assert 'Not convertible.'in (D/'failed-attempt/command.log').read_text()
record={'schema':'persistent_string_promotion_v4_failure_root_metadata_disposition_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'actual_tool_session':35992,'actual_tool_terminal_collected':True,'actual_tool_terminal_exit_code':1,'exact_reviewed_guard_dispatch_and_all_actual_returns_verified':True,'outer_status':'producer_failed','compile_markers':687,'reuse_markers':sum(v[2]=='reused'for v in markers),'fresh_compile_markers':sum(v[2]=='compiled'for v in markers),'required_modules':694,'command_receipt_count':113,'receipt_status_counts':statuses,'failed_module':'AguaLArenaPoolCopy0Loop','failed_source_line':87,'failure':'Rocq Not convertible','failure_kind':'proof_script_conversion_failure_not_resource_refusal','observed_command_parent_pids':sorted(parents),'checked_files':checked,'retained_copies':copies,'whole_failed_generation_archived':False,'complete_control_union_accepted':False,'fresh_current_absence_observed':False,'kernel_audit_performed':False,'failed_generation_reusable_or_accepted':False,'proof_acceptance':False,'full_port_complete':False}
result=save(C/'persistent-string-promotion-v4-failure-root-metadata-disposition-v1.json',record);print(json.dumps({'root_disposition':result,'retained_files':len(copies),'command_receipts':113,'compile_markers':687,'receipt_status_counts':statuses,'observed_command_parent_pids':sorted(parents),'whole_generation_archived':False,'full_port_complete':False}))
