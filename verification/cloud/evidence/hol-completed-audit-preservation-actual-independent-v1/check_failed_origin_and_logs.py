"""Supplementary finite metadata checks, using only the already checked 888-file whitelist."""
import base64,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence';D=E/'hol-completed-audit-preservation-actual-independent-v1'
main=json.loads((D/'actual-check-results.json').read_text());pins=main['checked_files'];read=[]
def load_bytes(path):
 p=str(path);assert p in pins
 assert not(p.endswith('.tar.gz')or '.tar.gz.part-'in p)
 raw=Path(p).read_bytes();assert hashlib.sha256(raw).hexdigest()==pins[p];read.append(p);return raw
def load(path):return json.loads(load_bytes(path))
before=load(E/'hol-completed-audit-failure-preserved-v1/inventory-before.json')
def archived(name):
 item=before[name];assert item['kind']=='file'and item['path']in pins and item['sha256']==pins[item['path']]
 return load(item['path'])
def same(a,b):
 if type(a)is not type(b):return False
 if type(a)is dict:return a.keys()==b.keys()and all(same(a[k],b[k])for k in a)
 if type(a)is list:return len(a)==len(b)and all(same(x,y)for x,y in zip(a,b))
 return a==b
def flags(v):assert v['proof_acceptance']is False and v['full_port_complete']is False
try:
 failure=archived('child-audit/guard-failure.json');terminal=archived('outer/tool-terminal-collection.json');outcome=archived('outer/outer-outcome.json');concrete=archived('root-activation/concrete.json')
 receipt_names=[n for n in before if n.startswith('job-evidence/')and n.endswith('/receipt.json')];assert len(receipt_names)==1
 receipt=archived(receipt_names[0]);assert receipt['exit_code']==1 and type(receipt['exit_code'])is int and receipt['status']=='command_failed'
 assert len(receipt['inputs'])==794 and same(receipt['inputs'],concrete['expected_input_sha256'])and receipt['command']==concrete['guard_command_argv']
 for p,digest in receipt['inputs'].items():assert p in pins and pins[p]==digest
 assert terminal['tool']=='write_stdin'and terminal['session_id']==terminal['arguments']['session_id']==82422 and terminal['tool_result']['exit_code']==1
 assert terminal['start']['tool']=='exec_command'and terminal['start']['tool_result']['session_id']==82422
 assert same(json.loads(terminal['tool_result']['output']),outcome)and outcome['outer_exit_code']==1
 transcript=load_bytes(before['outer/runner-combined-output.bin']['path']);env=outcome['runner_combined_output']
 assert env['encoding']=='base64'and env['exists']is True and base64.b64decode(env['data'],validate=True)==transcript
 assert env['byte_count']==len(transcript)and env['sha256']==hashlib.sha256(transcript).hexdigest()
 assert failure['exception']=="ValueError: Invalid isoformat string: '2026-12-10 13:53:49 UTC'"and failure['prior_group_scan']is None
 for v in(failure,terminal,outcome,receipt,concrete):flags(v)
 logs=[]
 for prefix in('hol-completed-audit-failure-preservation','hol-completed-audit-portable'):
  root=load(E/(prefix+'-root-launch-v1/root-evidence-observation.json'));success=load(root['receipt']['path']);log_path=Path(root['receipt']['path']).parent/'command.log';log=load(log_path);flags(log)
  assert log['manifest']in success['outputs']and log['manifest_sha256']==success['outputs'][log['manifest']]
  if prefix.endswith('preservation'):assert log['members']==829 and log['archive']==root['archive']
  else:assert log['parts']==3 and log['archive_sha256']==main['whole_archive_sha256']
  logs.append({'session_id':root['session_id'],'path':str(log_path),'sha256':pins[str(log_path)],'manifest':{'path':log['manifest'],'sha256':log['manifest_sha256']}})
 report={'schema':'hol_completed_audit_preservation_actual_failed_origin_and_logs_checks_v1','failed_session_id':82422,'failed_terminal_explicitly_collected':True,'failed_exit_code':1,'failed_receipt_declared_input_count':794,'exact_failed_guard_command':True,'failure_before_auditor':True,'failure_exception':failure['exception'],'complete_failed_outer_transcript_bytes':len(transcript),'successful_worker_logs':logs,'parsed_file_pins':{p:pins[p]for p in sorted(set(read))},'archive_decoded':False,'ordinary42729_terminal_recovered':False,'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False}
 with(D/'failed-origin-and-logs-check-results.json').open('x')as f:json.dump(report,f,sort_keys=True,indent=2);f.write('\n')
 print(json.dumps({'failed_session_id':82422,'failed_exit_code':1,'failed_input_count':794,'parsed_files':len(set(read)),'successful_worker_logs':len(logs),'archive_decoded':False}))
except BaseException as exc:
 with(D/'failed-supplement-attempt.json').open('x')as f:json.dump({'type':type(exc).__name__,'message':str(exc),'archive_decoded':False},f,sort_keys=True,indent=2);f.write('\n')
 raise
