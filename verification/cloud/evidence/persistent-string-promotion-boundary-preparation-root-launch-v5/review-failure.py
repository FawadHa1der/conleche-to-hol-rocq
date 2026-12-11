"""Preserve and verify actual failed capture; no retry or proof acceptance."""
import ast,datetime,hashlib,json,math,shlex
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
O=E/'persistent-string-promotion-boundary-preparation-root-launch-v5';A=E/'persistent-string-promotion-boundary-preparation-v5';checked={}
def read(path,sha=None):
 path=str(path);raw=Path(path).read_bytes();h=hashlib.sha256(raw).hexdigest();assert sha is None or h==sha,path;checked[path]=h;return raw
def doc(path,sha=None):return json.loads(read(path,sha))
def ref(path):return {'path':str(path),'sha256':checked[str(path)]}
collection=doc(O/'tool-terminal-collection.json');outcome=doc(A/'outcome.json')
request_path=C/'persistent-string-promotion-boundary-preparation-root-disposition-v5.json';request=doc(request_path,'a4428a22f0c51d00e4d0d8c316d45f2a84da6445aef21cea27255ba1e6a8fac7')
template=doc(E/'persistent-string-promotion-boundary-preparation-template-correction-v4/command-template.json','0702dfb50ce9f1c8e29007f3a154d016de68f63b2efd65055926e9bded1c31f3')
argv=template['argv'];assert argv[-1]is None;argv[-1]=checked[str(request_path)]
post=E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py';raw=read(post,'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3')
names=set('require canon same strict_json integer utc no_acceptance validate_collection'.split());nodes=[n for n in ast.parse(raw).body if isinstance(n,ast.FunctionDef)and n.name in names];assert {n.name for n in nodes}==names
schema=ast.dump(ast.parse("collection['schema'] == 'hol_remaining100_completed_audit_actual_tool_terminal_collection_v1'",mode='eval').body,include_attributes=False)
exit_shape=ast.dump(ast.parse("result['exit_code'] == 0",mode='eval').body,include_attributes=False)
counts={'schema':0,'exit':0}
class Adapt(ast.NodeTransformer):
 def visit_Compare(self,n):
  shape=ast.dump(n,include_attributes=False)
  if shape==schema:counts['schema']+=1;return ast.copy_location(ast.parse("collection['schema'] == 'persistent_string_promotion_boundary_preparation_actual_tool_terminal_collection_v1'",mode='eval').body,n)
  if shape==exit_shape:counts['exit']+=1;return ast.copy_location(ast.parse("result['exit_code'] == 1",mode='eval').body,n)
  return self.generic_visit(n)
module=ast.fix_missing_locations(Adapt().visit(ast.Module(body=nodes,type_ignores=[])));assert counts=={'schema':1,'exit':1}
ns={'ROOT':str(R),'json':json,'math':math,'datetime':datetime,'shlex':shlex};exec(compile(module,'<pure exact failure full11 schema and exit specialization>','exec'),ns)
ns['validate_collection'](collection,argv,outcome)
assert collection['session_id']==43674 and collection['tool_result']['chunk_id']=='9132fb' and len(collection['collections'])==1
assert collection['start']==doc(O/'start.json') and collection['collections'][0]==doc(O/'poll-001.json')
assert collection['start']['arguments']==doc(O/'command-request.json')['arguments']
assert outcome['source_arguments']==[argv[5],argv[7],argv[8]] and outcome['root_request']==ref(request_path)
assert outcome['error']=={'message':'pre-open identity differs from captured inventory','type':'CaptureFailure'}
assert outcome['captured_input_count']==2337 and outcome['captured_input_bytes']==635171883
assert outcome['second_full_read_count']==outcome['final_identity_check_count']==0
for key in ('full_production_prepare_returned','fixed_outputs_complete','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'):assert outcome[key]is False
for value in outcome['files'].values():read(value['path'],value['sha256'])
inventory=doc(A/'input-inventory.json');declared=doc(A/'declared-input-refs.json');completed=doc(A/'checked-input-refs.json')
rows=[json.loads(line)for line in read(A/'first-pass.jsonl').splitlines()];assert len(rows)==2338 and rows[-1]==outcome['failure_observation']
assert len(completed)==2337 and len(inventory)==len(declared)==4282
assert [row['path']for row in rows[:-1]]==sorted(declared)[:2337]
assert sum(row['bytes_observed']for row in rows)==635171883
for row in rows[:-1]:
 path=row['path'];assert row['completed']is True and row['error']is None
 assert row['observed_sha256']==row['expected_sha256']==declared[path]==completed[path]
 assert row['identity']==inventory[path]['identity'] and row['ancestors']==inventory[path]['ancestors']
 assert row['bytes_observed']==inventory[path]['identity']['size']
failed_path=Path(outcome['failure_observation']['path']);assert failed_path==E/'audit-name-promotion-control-f7-literals-v1.py'
prior=inventory[str(failed_path)];s=failed_path.lstat();current={k:getattr(s,'st_'+k)for k in prior['identity']}
assert current==prior['identity'];read(failed_path,prior['expected_sha256'])
ancestors={str(p):{k:getattr(p.lstat(),'st_'+k)for k in old}for p,old in [(Path(path),value)for path,value in prior['ancestors'].items()]}
differences={path:{k:[old[k],ancestors[path][k]]for k in old if old[k]!=ancestors[path][k]}for path,old in prior['ancestors'].items()if old!=ancestors[path]}
assert differences=={str(E):{'nlink':[706,708]}},differences
assert outcome['failure_observation']['identity']is outcome['failure_observation']['ancestors']is None
children=[]
for path in [E/'persistent-string-promotion-final-boundary-review-source-v3',E/'persistent-string-promotion-v5-downstream-independent-source-v1']:
 s=path.lstat();t=datetime.datetime.fromtimestamp(s.st_ctime,datetime.timezone.utc)
 assert ns['utc'](outcome['started_utc'])<=t<=ns['utc'](outcome['finished_utc'])
 children.append({'path':str(path),'dev':s.st_dev,'ino':s.st_ino,'ctime_ns':s.st_ctime_ns,'mtime_ns':s.st_mtime_ns,'nlink':s.st_nlink})
assert not (E/'persistent-string-promotion-boundary-bindings-v5').exists()
read(__file__)
record=dict(schema='persistent_string_promotion_boundary_preparation_failure_root_disposition_v2',issuer='root',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
 checked_files=dict(sorted(checked.items())),actual_tool_terminal_collected=True,actual_tool_session=43674,terminal_chunk='9132fb',actual_tool_terminal_exit_code=1,
 full_unchanged_start_and_all_polls_verified=True,root_request=ref(request_path),collection=ref(O/'tool-terminal-collection.json'),outcome=ref(A/'outcome.json'),
 completed_first_pass_files=2337,completed_first_pass_bytes=635171883,second_pass_files=0,final_identity_checks=0,
 failed_leaf_post_terminal_identity_equals_inventory=True,failed_leaf_post_terminal_hash_matches=True,
 post_terminal_ancestor_differences=differences,new_evidence_children_with_ctime_in_capture_interval=children,
 failure_time_current_identity_was_not_recorded=True,post_terminal_comparison_is_not_a_failure_time_snapshot=True,
 diagnosis='Concurrent creation of two evidence directories explains parent nlink706 to708 and the strict pre-open inventory refusal; retain the check and quiesce all writers for retry.',
 originals_modified_by_capture=False,whole_attempt_metadata_retained=True,actual_full_preparation_accepted=False,
 ordinary_proof_or_audit_command_job_created=False,required_ordinary_history_groups=351,required_ordinary_history_controls=33,
 prepared_output_directory_created=False,failed_attempt_reusable_as_origin=False,gate_issued=False,compiler_launch_authorized=False,
 proof_acceptance=False,full_port_complete=False)
out=C/'persistent-string-promotion-boundary-preparation-failure-root-disposition-v2.json'
with out.open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'root_failure':{'path':str(out),'sha256':hashlib.sha256(out.read_bytes()).hexdigest()},'checked_metadata_files':len(checked),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
