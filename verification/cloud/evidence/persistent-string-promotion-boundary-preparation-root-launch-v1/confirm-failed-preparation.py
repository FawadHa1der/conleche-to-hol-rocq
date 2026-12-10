import datetime, hashlib, json, pathlib, shlex
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=E/'persistent-string-promotion-boundary-preparation-root-launch-v1';H=E/'persistent-string-promotion-boundary-preparation-source-v1';A=E/'persistent-string-promotion-boundary-preparation-v1';checked={}
def read(p,d=None):
    p=pathlib.Path(p);raw=p.read_bytes();s=hashlib.sha256(raw).hexdigest();assert d is None or s==d,(p,s,d);checked[str(p)]=s;return raw
def obj(p,d=None):return json.loads(read(p,d))
def canonical(v):return json.dumps(v,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n'
collection=obj(O/'tool-terminal-collection.json','6352bdac6e214f205497e36b1e01a0cab7816ed5ded27fae507da87bb2eab892')
assert set(collection)==set('schema recorded_utc session_id tool arguments tool_result start collections direct_tool_terminal_collected proof_acceptance full_port_complete'.split())
assert collection['schema']=='persistent_string_promotion_boundary_preparation_actual_tool_terminal_collection_v1'
assert collection['session_id']==4053 and collection['direct_tool_terminal_collected']is True
assert collection['proof_acceptance']is False and collection['full_port_complete']is False
start=collection['start'];polls=collection['collections'];assert len(polls)==1
assert start==obj(O/'start.json') and polls[0]==obj(O/'poll-001.json')
assert start['tool']=='exec_command' and start['tool_result']['session_id']==4053 and 'exit_code'not in start['tool_result']
last=polls[0];assert last['tool']=='write_stdin' and last['arguments']['session_id']==4053 and last['arguments']['chars']==''
assert last['tool_result']['exit_code']==1 and 'session_id'not in last['tool_result']
assert all(collection[k]==last[k]for k in ('tool','arguments','tool_result'))
request_path=C/'persistent-string-promotion-boundary-preparation-root-disposition-v1.json'
request=obj(request_path,'96c4c3d6e4491a79e01d6279502a2b25d22a60bf0389b9fec2e78dfef313c1c9')
template=obj(H/'command-template.json','6248cb6d7a326463bb101463aeaf20c0b9ea9cf46d0287739919bda05f381795')
argv=template['argv'];assert argv[-1]is None;argv[-1]=checked[str(request_path)]
assert start['arguments']['cmd']==shlex.join(argv) and start['arguments']['workdir']==str(R)
assert obj(O/'command-request.json')['arguments']==start['arguments']
outcome=obj(A/'outcome.json','54b2b9d6882ac9d7716d63d6a1e587f7b4accb03760fc626263254dfc20c3912')
assert start['tool_result']['output']+last['tool_result']['output']==canonical(outcome)
assert outcome['source_arguments']==[argv[5],argv[7],argv[8]]
assert outcome['error']=={'type':'KeyError','message':"'/workspace/.proof-native/cloud-bootstrap/native-conagua-default-v1.log'"}
assert outcome['full_production_prepare_returned']is False and outcome['fixed_outputs_complete']is False
assert outcome['captured_input_count']==2808 and outcome['captured_input_bytes']==1321351301
assert outcome['second_full_read_count']==0 and outcome['final_identity_check_count']==0
assert all(outcome[k]is False for k in ('gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'))
for ref in outcome['files'].values():read(ref['path'],ref['sha256'])
pins=obj(A/'declared-input-refs.json');assert pins==obj(A/'checked-input-refs.json')
inventory=obj(A/'input-inventory.json');assert set(inventory)==set(pins)
rows=[json.loads(line)for line in read(A/'first-pass.jsonl').splitlines()];assert len(rows)==2808
assert [row['path']for row in rows]==sorted(pins)
total=0
for row in rows:
    p=row['path'];inv=inventory[p]
    assert row['completed']is True and row['error']is None
    assert row['observed_sha256']==row['expected_sha256']==pins[p]
    assert row['identity']==inv['identity'] and row['ancestors']==inv['ancestors']
    assert row['bytes_observed']==inv['identity']['size'];total+=row['bytes_observed']
assert total==1321351301 and not (A/'second-pass.jsonl').exists()
assert not (E/'persistent-string-promotion-boundary-bindings-v8').exists()
for ref in request.values():
    if type(ref)is dict and set(ref)=={'path','sha256'}:read(ref['path'],ref['sha256'])
read(pathlib.Path(__file__).resolve());record={'schema':'persistent_string_promotion_boundary_preparation_failure_root_disposition_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_files':dict(sorted(checked.items())),'actual_tool_session':4053,'actual_tool_terminal_exit_code':1,'actual_tool_terminal_collected':True,'failure':'Full unchanged V3 prepare requested historical native default log absent from finite binding.','missing_input':'/workspace/.proof-native/cloud-bootstrap/native-conagua-default-v1.log','first_full_pass_observed_count':2808,'first_full_pass_observed_bytes':1321351301,'first_pass_journals_match_declared_pins':True,'second_full_pass_observed_count':0,'full_preparation_returned':False,'prepared_output_generation_absent':True,'independent_physical_reread_performed':False,'ordinary_proof_or_audit_command_job_created':False,'actual_full_preparation_accepted':False,'gate_issued':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
raw=(json.dumps(record,sort_keys=True,indent=2)+'\n').encode();p=C/'persistent-string-promotion-boundary-preparation-failure-root-disposition-v1.json'
with p.open('xb')as f:f.write(raw)
print(json.dumps({'path':str(p),'sha256':hashlib.sha256(raw).hexdigest(),'checked_files':len(checked),'terminal_exit':1,'first_full_pass':len(rows),'full_preparation_accepted':False}))
