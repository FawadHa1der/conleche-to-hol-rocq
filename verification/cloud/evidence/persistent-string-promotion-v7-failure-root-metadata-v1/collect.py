"""Bounded failure metadata preservation; not a whole-tree archive or proof acceptance."""
import datetime,hashlib,json,os,re,shlex,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';B=Path('/workspace/.proof-native/linux-persistent-string-promotion-v7');A=E/'persistent-string-promotion-actual-launch-v7';H=E/'persistent-string-promotion-v7-failure-root-metadata-v1';D=H/'retained';D.mkdir(exist_ok=False);checked={};copies={}
def raw(p,d=None):
    p=Path(p);before=p.lstat();assert stat.S_ISREG(before.st_mode)and before.st_nlink==1 and before.st_size<=64*2**20
    b=p.read_bytes();after=p.lstat();assert (before.st_ino,before.st_size,before.st_mtime_ns,before.st_ctime_ns)==(after.st_ino,after.st_size,after.st_mtime_ns,after.st_ctime_ns)
    s=hashlib.sha256(b).hexdigest();assert d is None or s==d,(str(p),s,d);checked[str(p)]=s;return b
def doc(p,d=None):return json.loads(raw(p,d))
def capture(p,name,d=None):
    p=Path(p);b=raw(p,d)
    if str(p) in adopted:
        v=adopted[str(p)];assert raw(v['path'],v['sha256'])==b
        copies[str(p)]={**v,'bytes':len(b)}
    else:
        assert p==B/'AguaLArenaNameStringPromotionPreparation.v',str(p)
        target=D/name;target.parent.mkdir(parents=True,exist_ok=True)
        with target.open('xb')as f:f.write(b);f.flush();os.fsync(f.fileno())
        copies[str(p)]={'path':str(target),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
    return b
def same(a,b):return json.dumps(a,sort_keys=True,allow_nan=False)==json.dumps(b,sort_keys=True,allow_nan=False)
def save(p,v):
    b=(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();p.open('xb').write(b);return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
peer_path=C/'persistent-string-promotion-generation7-failure-independent-review-v1.json'
peer=doc(peer_path,'f7f0fe0404ebd40c268cefed138dbf2ea5d893238c0b69e93a3e32f0a5c5d9a5')
assert peer['failure_accountability_review_passed']is True and peer['full_port_complete']is False and peer['proof_acceptance']is False
for path,digest in peer['checked_files'].items():raw(path,digest)
results=doc(E/'persistent-string-promotion-generation7-failure-independent-v1/results.json','2f7634278e57a6fe14ba97cd7bd184f6cb697cf064593db9389f8afa48d05603')
adopted=peer['retained_copies'];assert adopted==results['retained_copies']and len(adopted)==147
for path,value in adopted.items():
    b=raw(path,value['sha256']);assert raw(value['path'],value['sha256'])==b
    copies[path]={**value,'bytes':len(b)}
markers_doc=doc(peer['marker_copy_metadata']['path'],peer['marker_copy_metadata']['sha256'])
for path,digest in markers_doc['checked_files'].items():raw(path,digest)
for kind in ('markers','copies'):
    dirname='compiled'if kind=='markers'else'copies'
    for name,value in markers_doc[kind].items():
        p=B/dirname/(name+'.json');assert str(p)==value['original_path'] and doc(p,value['sha256'])==value['record']
census=doc(peer['generation_stat_census']['path'],peer['generation_stat_census']['sha256'])
assert(census['file_count'],census['directory_count_including_root'],census['total_file_bytes'])==(12441,721,97433822)
collection_path=E/'persistent-string-promotion-gate-materialization-root-launch-v8/guard-tool-terminal-collection.json';collection=json.loads(capture(collection_path,'control/tool-terminal-collection.json'))
assert set(collection)==set('schema recorded_utc session_id tool arguments tool_result start collections direct_tool_terminal_collected proof_acceptance full_port_complete'.split())
assert collection['schema']=='persistent_string_promotion_recovery_actual_tool_terminal_collection_v1'and collection['direct_tool_terminal_collected']is True and collection['session_id']==48634
loader=raw(E/'hol-completed-audit-failure-preservation-source-v1/exact-source-dispatch-guard.py.txt','3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694').decode()
guard=E/'run-persistent-string-promotion-guard-v12.py';raw(guard,'0e19b3665e8c2aa3e6b050321dd0fd6f215cda582794e309c407abacd92ab3a5')
argv=['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','-I','-B','-c',loader,str(guard),'0e19b3665e8c2aa3e6b050321dd0fd6f215cda582794e309c407abacd92ab3a5',str(E/'persistent-string-promotion-boundary-bindings-v7/root-one-shot-gate.json'),'b3378934d15e47b1a3a881c94915362409e58158be1f51b859b5bd7496d17a5b']
raw(Path(argv[-2]),argv[-1])
start=collection['start'];assert start['tool']=='exec_command'and start['arguments']['cmd']==shlex.join(argv)and start['arguments']['workdir']==str(R)
calls=[start,*collection['collections']];assert [x['tool_result']['chunk_id']for x in calls]==['9c7cf9','945b4f','9a35e0','e98a5f','d92acb'];stdout='';last_time=None
for n,call in enumerate(calls):
    value=call['tool_result'];assert type(value['chunk_id'])is str and type(value['output'])is str;stdout+=value['output']
    if n:
        assert call['tool']=='write_stdin'and type(call['arguments']['session_id'])is int and call['arguments']['session_id']==48634 and call['arguments'].get('chars','')==''
        t=datetime.datetime.fromisoformat(call['recorded_utc']);assert last_time is None or last_time<=t;last_time=t
    if n<len(calls)-1:assert type(value['session_id'])is int and value['session_id']==48634 and 'exit_code'not in value
    else:assert type(value['exit_code'])is int and value['exit_code']==1 and 'session_id'not in value
for k in ('tool','arguments','tool_result'):assert same(collection[k],calls[-1][k])
assert last_time<=datetime.datetime.fromisoformat(collection['recorded_utc'])
for name in ('launch-start.json','preflight.json','outer-outcome.json'):capture(A/name,'outer/'+name)
terminal=doc(A/'outer-outcome.json');assert same(json.loads(stdout),terminal)and terminal['status']=='producer_failed'and terminal['outer_exit_code']==terminal['producer_exit_code']==1
order='schema started_utc finished_utc status outer_exit_code producer_exit_code outer_log command_argv expected_request_sha256 root_gate_path root_gate_sha256 proof_acceptance full_port_complete'.split();assert set(terminal)==set(order)and stdout==json.dumps({k:terminal[k]for k in order},allow_nan=False)+'\n'
assert terminal['root_gate_sha256']==argv[-1]and terminal['proof_acceptance']is False and terminal['full_port_complete']is False
log=capture(Path(terminal['outer_log']),'producer/outer.log').decode();markers=[(int(a),b,c)for a,b,c in re.findall(r'(?m)^(\d+)/694 ([A-Za-z0-9_]+): (\w+)\s*$',log)]
assert len(markers)==692 and markers[-1][0]==692
for name in ('partial-extension-result.json','request.json','source-plan.json','source-pins.json','identity.json','origin-index.json','coqdep.json'):capture(B/name,'producer/'+name)
partial=doc(B/'partial-extension-result.json');assert partial['status']=='not_passed'and partial['proof_acceptance']is False and partial['full_port_complete']is False and len(partial['commands'])==118
leaders=[];statuses={};parents=set()
for i,command in enumerate(partial['commands']):
    receipt=json.loads(capture(Path(command['receipt']),'receipts/%03d-%s.json'%(i,command['label']),command['receipt_sha256']))
    statuses[receipt['status']]=statuses.get(receipt['status'],0)+1;leaders.append(receipt['leader']);parents.add(receipt['leader']['ppid'])
    assert receipt['proof_acceptance']is False and receipt['full_port_complete']is False
assert len({x['pgrp']for x in leaders})==118
failed=partial['commands'][-1];assert failed['label']=='compile_AguaLArenaNameStringPromotionPreparation'
failure_dir=Path(failed['receipt']).parent
for p in sorted(failure_dir.iterdir()):assert p.is_file();capture(p,'failed-attempt/'+p.name)
capture(B/'AguaLArenaNameStringPromotionPreparation.v','failed-source/AguaLArenaNameStringPromotionPreparation.v','a7debe5c5dd6c16bbbd344cb089bb72ce6bd52c17e6045a00dec6a70964f0f4e')
failed_receipt=doc(failure_dir/'receipt.json');assert failed_receipt['status']=='command_failed' and failed_receipt['failure']=='RuntimeError: nonzero command exit' and failed_receipt['exit_code']==1
assert failed_receipt['policy']['timeout_seconds']==300 and 0<=failed_receipt['elapsed_seconds']<1
assert [v[0]for v in markers]==list(range(1,693)) and sum(v[2]=='reused_partial_certificate'for v in markers)==577 and sum(v[2]=='compiled'for v in markers)==115
assert markers[-2:]==[(691,'AguaLArenaPoolCopy0Facts','compiled'),(692,'AguaLArenaPoolCopy0StringQuery','compiled')]
assert not any('audit'in c['label']for c in partial['commands'])
assert raw(R/'rocq/AguaLArenaNameStringPromotionPreparation.v','a7debe5c5dd6c16bbbd344cb089bb72ce6bd52c17e6045a00dec6a70964f0f4e')==raw(B/'AguaLArenaNameStringPromotionPreparation.v')
assert b"line 121, characters 99-100" in raw(failure_dir/'command.log')
raw(H/'derivation.json')
raw(Path(__file__).resolve())
record={'schema':'persistent_string_promotion_v7_failure_root_metadata_disposition_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'actual_tool_session':48634,'actual_tool_terminal_collected':True,'actual_tool_terminal_exit_code':1,'exact_reviewed_guard_dispatch_and_all_actual_returns_verified':True,'outer_status':'producer_failed','compile_markers':692,'reuse_markers':sum(v[2]=='reused_partial_certificate'for v in markers),'fresh_compile_markers':sum(v[2]=='compiled'for v in markers),'required_modules':694,'command_receipt_count':118,'receipt_status_counts':statuses,'failed_module':'AguaLArenaNameStringPromotionPreparation','failed_source_line':121,'failure':'RuntimeError: nonzero command exit','failure_kind':'compiler_syntax_error_unbalanced_intro_pattern','failure_receipt':{'path':str(failure_dir/'receipt.json'),'sha256':checked[str(failure_dir/'receipt.json')]},'elapsed_seconds':failed_receipt['elapsed_seconds'],'sampled_peak_group_rss_bytes':failed_receipt['sampled_peak_group_rss_bytes'],'minimum_headroom_bytes':failed_receipt['minimum_headroom_bytes'],'stop_action':failed_receipt.get('stop_action'),'observed_command_parent_pids':sorted(parents),'checked_files':checked,'retained_copies':copies,'whole_failed_generation_archived':False,'complete_control_union_accepted':False,'fresh_current_absence_observed':False,'kernel_audit_performed':False,'failed_generation_reusable_or_accepted':False,'proof_acceptance':False,'full_port_complete':False}
record.update({'independent_review':{'path':str(peer_path),'sha256':checked[str(peer_path)]},'shared_retained_copies_adopted_after_native_byte_comparison':147,'generation_stat_census':peer['generation_stat_census'],'scope':'Root bounded metadata/terminal/source review; no .vo or glob payload reads, whole generation archive/readback remains pending. No new origin or kernel acceptance.'})
result=save(C/'persistent-string-promotion-v7-failure-root-metadata-disposition-v1.json',record);print(json.dumps({'root_disposition':result,'retained_files':len(copies),'command_receipts':118,'compile_markers':692,'receipt_status_counts':statuses,'observed_command_parent_pids':sorted(parents),'whole_generation_archived':False,'full_port_complete':False}))
