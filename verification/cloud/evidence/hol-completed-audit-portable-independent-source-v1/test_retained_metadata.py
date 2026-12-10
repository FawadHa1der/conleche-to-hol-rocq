"""Finite explicitly authorized metadata only; archived path labels are never opened."""
import ast,copy,hashlib,json,pathlib,re,stat
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
S=E/'hol-completed-audit-portable-source-v1/worker.py';D=E/'hol-completed-audit-portable-independent-source-v1'
raw=S.read_bytes();tree=ast.parse(raw)
preserved=E/'hol-completed-audit-failure-preserved-v1'
receipt=pathlib.Path('/workspace/.proof-native/hol-completed-audit-failure-preservation-jobs-v1/20261210T154116-d8c0b8b115da4629b9f46a6419734f65/receipt.json')
observation=E/'hol-completed-audit-failure-preservation-root-launch-v1/root-evidence-observation.json'
pins={str(preserved/'archive-manifest.json'):'05dc5678c3afcd7fbcbb0d039d4d2144f7f388b032a9302d6c07fa7e04fdc323',
 str(preserved/'inventory-before.json'):'db44fc936376ed25eb2ebb55be19e5405db0c51fde2bf2b370e547d0a16a130b',
 str(preserved/'inventory-after.json'):'db44fc936376ed25eb2ebb55be19e5405db0c51fde2bf2b370e547d0a16a130b',
 str(receipt):'de0923d5feefd8215b14a099ac351b46538acba8ef63f82857f2e16ffde5e079',
 str(observation):'6a9fa9f85d1953e90524498af6b124cf49811c410359de929563ed844b7a3d80'}
values={}
for p,digest in pins.items():
 data=pathlib.Path(p).read_bytes();assert hashlib.sha256(data).hexdigest()==digest;values[p]=json.loads(data)
ns={'Path':pathlib.Path,'PurePosixPath':pathlib.PurePosixPath,'re':re,'stat':stat,
 'STAT_KEYS':('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns'),
 'ARCHIVE':preserved/'whole-failed-audit-generation.tar.gz','ARCHIVE_SHA':'3e62f0f380a44b589d97eaeda668bc93a43680ea64d670eb77d7d5ddd169aa05',
 'ARCHIVE_BYTES':132759064,'PRESERVED':preserved,'PINS':pins}
names={'need','same','lexical','validate_expected'}
nodes=[n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name in names]
assert {n.name for n in nodes}==names
exec(compile(ast.Module(body=nodes,type_ignores=[]),'pure-retained-metadata-validator','exec'),ns)
baseline=[values[str(preserved/'inventory-before.json')],values[str(preserved/'archive-manifest.json')],values[str(receipt)],values[str(observation)]]
assert ns['same'](baseline[0],values[str(preserved/'inventory-after.json')])
checks=[]
def good(name,call):call();checks.append({'name':name,'expected':'pass','passed':True})
def bad(name,change):
 fixture=copy.deepcopy(baseline);change(fixture)
 try:ns['validate_expected'](*fixture)
 except (RuntimeError,ValueError,TypeError,KeyError):
  checks.append({'name':name,'expected':'refusal','passed':True});return
 raise AssertionError('accepted '+name)
good('all829_entries_exact_passed_receipt_and_pending_root_boundary',lambda:ns['validate_expected'](*baseline))
name=next(k for k,v in baseline[0].items()if v['kind']=='file')
bad('missing_member',lambda a:a[0].pop(name))
for field,value in [('path','/synthetic-only/.env'),('mode',stat.S_IFLNK|0o644),('nlink',2),('size',True),('mtime_ns',-1),('sha256','x'*64),('extra','unexpected')]:
 bad('member_'+field,lambda a,k=field,v=value:a[0][name].update({k:v}))
for key,value in [('members',True),('original_members',818),('outer_session',42729),('outer_exit_code',0),('accepted_HOL_replay_units_unchanged',243),('whole_generation_preserved',False),('usable_as_origin',True),('auditor_reached',True),('original42729_terminal_still_lost',False)]:
 bad('manifest_'+key,lambda a,k=key,v=value:a[1].update({k:v}))
for key,value in [('schema',True),('exit_code',1),('status','command_failed'),('runner_sha256','0'*64),('outputs',{})]:
 bad('receipt_'+key,lambda a,k=key,v=value:a[2].update({k:v}))
for key,value in [('session_id',True),('root_explicit_tool_terminal_collected',False),('complete_output_envelope_and_raw_transcript_verified',False),('independent_archive_payload_review_pending',False),('portable_archive_parts_pending',False)]:
 bad('root_'+key,lambda a,k=key,v=value:a[3].update({k:v}))
for index in (1,2,3):
 for key,value in [('proof_acceptance',0),('full_port_complete',True)]:
  bad('record'+str(index)+'_'+key,lambda a,i=index,k=key,v=value:a[i].update({k:v}))
assert S.read_bytes()==raw
report={'schema':'hol_completed_audit_portable_independent_retained_metadata_tests_v1','source_sha256':hashlib.sha256(raw).hexdigest(),
 'authorized_metadata':pins,'retained_member_count':829,'retained_file_count':824,'retained_directory_count':5,
 'retained_file_bytes':584901048,'checks':checks,'positive':1,'refusal':len(checks)-1,
 'original_member_paths_followed':False,'archive_payload_read':False,'actual_worker_main_invoked':False,
 'proof_acceptance':False,'full_port_complete':False}
with(D/'retained-metadata-test-results-v1.json').open('x')as f:json.dump(report,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({k:report[k]for k in ('source_sha256','positive','refusal','archive_payload_read')}))
