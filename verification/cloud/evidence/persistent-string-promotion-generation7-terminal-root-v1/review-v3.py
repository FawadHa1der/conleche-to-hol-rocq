"""Root actual terminal and finite failure-metadata review; no object payload reads."""
import datetime,hashlib,json,math,shlex,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';B=Path('/workspace/.proof-native/linux-persistent-string-promotion-v7');O=E/'persistent-string-promotion-gate-materialization-root-launch-v8';H=Path(__file__).parent;checked={}
def raw(p,h=None):
 p=Path(p);s=p.lstat();assert p.resolve()==p and stat.S_ISREG(s.st_mode) and s.st_nlink==1 and s.st_size<=16*2**20,p
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h,p;a=p.lstat();assert all(getattr(s,k)==getattr(a,k) for k in ('st_dev','st_ino','st_size','st_mtime_ns','st_ctime_ns'))
 assert str(p) not in checked or checked[str(p)]==d;checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(raw(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def utc(v):
 d=datetime.datetime.fromisoformat(v);assert d.utcoffset()==datetime.timedelta(0);return d
colp=O/'guard-tool-terminal-collection.json';col=doc(colp);assert set(col)==set('schema recorded_utc session_id tool arguments tool_result start collections direct_tool_terminal_collected proof_acceptance full_port_complete'.split())
assert col['schema']=='persistent_string_promotion_recovery_actual_tool_terminal_collection_v1' and col['direct_tool_terminal_collected'] is True and col['session_id']==48634 and col['proof_acceptance'] is col['full_port_complete'] is False
start=col['start'];assert set(start)=={'tool','arguments','tool_result'} and start['tool']=='exec_command' and start==doc(O/'guard-start.json')
req=doc(E/'persistent-string-promotion-gate-materialization-root-post-v8/guard-command-request.json','a43261bc55d6737ee19c26f1ca0fed708b0862f60ee2e13145ac8c6632e633ee');assert start['arguments']==req
cmd=doc(E/'persistent-string-promotion-gate-materialization-source-v5/guard-command-template.json','c2f3f443a146087d39b34ee2dcc17a02c48c9fc30921effd36815870c885ed42');argv=list(cmd['argv']);assert len(argv)==9 and argv[-1] is None;argv[-1]='b3378934d15e47b1a3a881c94915362409e58158be1f51b859b5bd7496d17a5b';assert req['cmd']==shlex.join(argv) and req['workdir']==str(R)
assert len(col['collections'])==4
calls=[start,*col['collections']];chunks=[];output='';previous=None
for i,call in enumerate(calls):
 if i:
  assert set(call)=={'tool','arguments','tool_result','recorded_utc'} and call['tool']=='write_stdin' and call==doc(O/('guard-poll-%03d.json'%i));t=utc(call['recorded_utc']);assert previous is None or previous<=t;previous=t
  assert call['arguments']['session_id']==48634 and call['arguments'].get('chars','')=='' and set(call['arguments'])<={'session_id','chars','yield_time_ms','max_output_tokens'}
 for k in ['yield_time_ms','max_output_tokens']:assert type(call['arguments'][k]) is int and call['arguments'][k]>0
 v=call['tool_result'];assert {'chunk_id','wall_time_seconds','original_token_count','output'}<=set(v)<={'chunk_id','wall_time_seconds','original_token_count','output','session_id','exit_code'}
 assert isinstance(v['output'],str) and type(v['original_token_count']) is int and v['original_token_count']>=0 and type(v['wall_time_seconds']) in (float,int) and math.isfinite(v['wall_time_seconds']) and v['wall_time_seconds']>=0
 assert type(v['chunk_id']) is str and v['chunk_id'] and v['chunk_id'] not in chunks;chunks.append(v['chunk_id']);output+=v['output']
 if i<len(calls)-1:assert v['session_id']==48634 and 'exit_code' not in v
 else:assert type(v['exit_code']) is int and v['exit_code']==1 and 'session_id' not in v
assert all(col[k]==calls[-1][k] for k in ('tool','arguments','tool_result'));assert previous<=utc(col['recorded_utc'])
outp=E/'persistent-string-promotion-actual-launch-v7/outer-outcome.json';out=doc(outp);keys='schema started_utc finished_utc status outer_exit_code producer_exit_code outer_log command_argv expected_request_sha256 root_gate_path root_gate_sha256 proof_acceptance full_port_complete'.split();assert set(out)==set(keys)
assert output==json.dumps({k:out[k] for k in keys},allow_nan=False)+'\n' and json.loads(output)==out
assert out['schema']=='persistent_string_promotion_recovery_outer_outcome_v7' and out['status']=='producer_failed' and type(out['outer_exit_code']) is type(out['producer_exit_code']) is int and out['outer_exit_code']==out['producer_exit_code']==1
assert utc(out['started_utc'])<=utc(out['finished_utc'])<=utc(col['recorded_utc']) and out['proof_acceptance'] is out['full_port_complete'] is False
plan=doc(C/'persistent-string-promotion-launcher-candidate-v12.json','23e6b1b3ca3450ba76c289eac30a9ed2038f59e538bc118dc6ad471b03514d76');assert out['command_argv']==plan['command_argv'] and out['expected_request_sha256']=='51427b3d099dc8716206cafd5fbfa217831493b98d980ba48cd215ce2ff60506' and out['root_gate_sha256']==argv[-1]
rp=B/'partial-extension-result.json';result=doc(rp,'d92fe342c826721785a5fa635a53e3ad0efa8615646eb7c98396cb0de7ece100');assert result['status']=='not_passed' and result['proof_acceptance'] is result['full_port_complete'] is False and len(result['commands'])==118
receipts=[]
for i,c in enumerate(result['commands']):
 v=doc(c['receipt'],c['receipt_sha256']);receipts.append(v);assert type(v['exit_code']) is int and v['exit_code']==(1 if i==117 else 0) and v['proof_acceptance'] is v['full_port_complete'] is False
 assert (c['label'] in ('coqdep_sort','coqdep_adjacency') if i<2 else c['label'].startswith('compile_'))
last=receipts[-1];attempt=Path(result['commands'][-1]['receipt']).parent
assert result['commands'][-1]['label']=='compile_AguaLArenaNameStringPromotionPreparation' and last['status']=='command_failed' and last['policy']['timeout_seconds']==300 and last['elapsed_seconds']<1
for n,h in last['evidence_files'].items():raw(attempt/n,h)
log=raw(attempt/'command.log');assert b'line 121, characters 99-100' in log and b"'|' or ']' expected" in log
markers=[doc(p) for p in sorted((B/'compiled').glob('*.json'))];assert len(markers)==692 and sum(m['kind']=='reused_partial_certificate' for m in markers)==577 and sum(m['kind']=='compiled' for m in markers)==115
assert not(B/'AguaLArenaNameStringPromotionPreparation.vo').exists()
source=raw(B/'AguaLArenaNameStringPromotionPreparation.v','a7debe5c5dd6c16bbbd344cb089bb72ce6bd52c17e6045a00dec6a70964f0f4e');assert source==raw(R/'rocq/AguaLArenaNameStringPromotionPreparation.v','a7debe5c5dd6c16bbbd344cb089bb72ce6bd52c17e6045a00dec6a70964f0f4e')
for n,b in [('failed-source.v',source),('failed-command.log',log),('failed-result.json',raw(rp)),('failed-receipt.json',raw(attempt/'receipt.json')),('outer-outcome.json',raw(outp))]:
 (H/n).open('xb').write(b);raw(H/n)
for n in ('review.py','attempt01-tool-return.json','derivation-v2.json'):raw(H/n)
for n in ('review-v2.py','attempt02-tool-return.json','derivation-v3.json'):raw(H/n)
raw(Path(__file__).resolve())
record={'schema':'persistent_string_promotion_generation7_root_terminal_disposition_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'full_terminal':ref(colp),'outer_outcome':ref(outp),'failed_result':ref(rp),'failed_receipt':ref(attempt/'receipt.json'),'checked_files':dict(sorted(checked.items())),'actual_session':48634,'actual_terminal_exit_code':1,'full_actual_start_all_polls_terminal_verified':True,'failed_module':'AguaLArenaNameStringPromotionPreparation','completed_marker_count':692,'original_reuse_markers':577,'fresh_compiled_markers':115,'command_receipts':118,'failure_elapsed_seconds':last['elapsed_seconds'],'failure_peak_sampled_group_rss_bytes':last['sampled_peak_group_rss_bytes'],'failure_minimum_headroom_bytes':last['minimum_headroom_bytes'],'failure_kind':'compiler syntax error at line121 chars99-100','recursive_kernel_audit_run':False,'whole_failed_generation_preservation_complete':False,'object_payloads_hashed_by_this_review':False,'new_endpoint_accepted':False,'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'persistent-string-promotion-generation7-root-terminal-disposition-v1.json';b=(json.dumps(record,sort_keys=True,indent=2)+'\n').encode();p.open('xb').write(b);print(json.dumps({'root_disposition':str(p),'sha256':hashlib.sha256(b).hexdigest(),'checked_files':len(checked),'markers':692,'receipts':118,'full_port_complete':False}))
