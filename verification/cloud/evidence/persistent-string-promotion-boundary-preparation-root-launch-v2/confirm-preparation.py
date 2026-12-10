import ast, datetime, hashlib, json, math, pathlib, shlex
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
O=E/'persistent-string-promotion-boundary-preparation-root-launch-v2';A=E/'persistent-string-promotion-boundary-preparation-v2';H=E/'persistent-string-promotion-boundary-preparation-source-v2';D=E/'persistent-string-promotion-boundary-bindings-v8';checked={}
def read(p,d=None):
    p=pathlib.Path(p);raw=p.read_bytes();s=hashlib.sha256(raw).hexdigest();assert d is None or s==d,(str(p),s,d);checked[str(p)]=s;return raw
def obj(p,d=None):return json.loads(read(p,d))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def canonical(v):return (json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
collection=obj(O/'tool-terminal-collection.json');outcome=obj(A/'outcome.json')
request_path=C/'persistent-string-promotion-boundary-preparation-root-disposition-v2.json';request=obj(request_path)
template=obj(H/'command-template.json','c91ed3c5c1d4d03373195e6d8fca79a5d19cedce9649bd1086a60dd3789311f7');argv=template['argv'];assert argv[-1]is None;argv[-1]=checked[str(request_path)]
assert collection['schema']=='persistent_string_promotion_boundary_preparation_actual_tool_terminal_collection_v1'
post=E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py';source=read(post,'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3')
names=set('require canon same strict_json integer utc no_acceptance validate_collection'.split());nodes=[n for n in ast.parse(source).body if isinstance(n,ast.FunctionDef)and n.name in names];assert {n.name for n in nodes}==names
ns={'ROOT':str(R),'json':json,'math':math,'datetime':datetime,'shlex':shlex};exec(compile(ast.Module(body=nodes,type_ignores=[]),str(post),'exec'),ns)
adapted=dict(collection);adapted['schema']='hol_remaining100_completed_audit_actual_tool_terminal_collection_v1';ns['validate_collection'](adapted,argv,outcome)
assert collection['start']==obj(O/'start.json')
for index,poll in enumerate(collection['collections'],1):assert poll==obj(O/('poll-%03d.json'%index))
assert obj(O/'command-request.json')['arguments']==collection['start']['arguments']
contract=obj(H/'terminal-collection-contract.json','35c76c8471cfb9307dfc4a3982e9f2a281f3adb667648be8cbd705e3a3582550')
assert set(outcome)==set(contract['successful_outcome_fields'])and set(outcome['files'])==set(contract['successful_file_keys'])
assert outcome['error']is None and outcome['traceback']is None and outcome['failure_observation']is None
assert outcome['full_production_prepare_returned']is True and outcome['fixed_outputs_complete']is True
assert outcome['captured_input_count']==outcome['second_full_read_count']==outcome['final_identity_check_count']==2833
assert outcome['captured_input_bytes']==1330047874
assert outcome['source_arguments']==[argv[5],argv[7],argv[8]] and outcome['root_request']==ref(request_path)
assert all(outcome[k]is False for k in ('gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'))
for descriptor in outcome['files'].values():read(descriptor['path'],descriptor['sha256'])
binding_path=E/'persistent-string-promotion-boundary-selection-v3/boundary-bindings.draft.json';binding=obj(binding_path,'da391aa7efbc0951cfa1f022ed60fa5fda9884b92cf782917e6b97352a5e3655');pins=binding['input_refs']
assert pins==obj(A/'declared-input-refs.json')==obj(A/'checked-input-refs.json')
inventory=obj(A/'input-inventory.json');assert set(inventory)==set(pins)
for journal in ('first-pass.jsonl','second-pass.jsonl'):
    rows=[json.loads(line)for line in read(A/journal).splitlines()];assert len(rows)==2833 and [row['path']for row in rows]==sorted(pins)
    total=0
    for row in rows:
        p=row['path'];inv=inventory[p];assert row['completed']is True and row['error']is None
        assert row['observed_sha256']==row['expected_sha256']==pins[p]
        assert row['identity']==inv['identity'] and row['ancestors']==inv['ancestors']
        assert row['bytes_observed']==inv['identity']['size'];total+=row['bytes_observed']
    assert total==1330047874
prepared=obj(D/'preparation-result.json');history=obj(D/'post-disposition-history.json')
assert set(prepared)==set('schema history history_ref complete_input_refs leaders required_absent_pids latest_history_utc post_disposition_sessions archive_representation physical_identity_or_current_absence_observed gate_issued compiler_launch_authorized proof_acceptance full_port_complete'.split())
assert prepared['schema']=='persistent_string_promotion_v8_boundary_preparation_v1'
assert prepared['history']==history and prepared['history_ref']==ref(D/'post-disposition-history.json')
assert read(D/'post-disposition-history.json')==canonical(history) and read(D/'preparation-result.json')==canonical(prepared)
assert prepared['complete_input_refs']=={**pins,str(D/'post-disposition-history.json'):checked[str(D/'post-disposition-history.json')]}
assert history['jobs']==binding['post_disposition_jobs'] and history['all_known_control_pids']==binding['all_known_control_pids']
assert history['recorded_utc']==binding['recorded_utc'] and history['root_disposition']==binding['auditor_bundle']['root_disposition']
assert history['all_jobs_since_disposition_listed']is True and history['all_command_receipts_listed']is True
assert prepared['post_disposition_sessions']==[72360,87689] and len(prepared['leaders'])==236
assert prepared['required_absent_pids']==sorted(binding['all_known_control_pids'])and len(prepared['required_absent_pids'])==20
assert all(prepared[k]is False for k in ('physical_identity_or_current_absence_observed','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'))
for descriptor in request.values():
    if type(descriptor)is dict and set(descriptor)=={'path','sha256'}:read(descriptor['path'],descriptor['sha256'])
metadata=obj(A/'metadata-capture.json')
for row in metadata:
    assert row['completed']is True and row['error']is None
    assert row['observed_sha256']==row['expected_sha256']==checked[row['path']]
assert ns['utc'](request['issued_utc'])<=ns['utc'](outcome['started_utc'])<=ns['utc'](outcome['finished_utc'])
read(pathlib.Path(__file__).resolve())
record={'schema':'persistent_string_promotion_boundary_preparation_root_actual_acceptance_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_files':dict(sorted(checked.items())),'actual_tool_terminal_collected':True,'actual_tool_session':collection['session_id'],'actual_tool_terminal_exit_code':0,'actual_full_preparation_accepted':True,'exact_reviewed_dispatch_and_full_collection_verified':True,'both_complete_input_pass_journals_verified':True,'input_count':2833,'input_bytes_per_pass':1330047874,'complete_input_count_with_history':2834,'preparation_result':ref(D/'preparation-result.json'),'history':ref(D/'post-disposition-history.json'),'independent_physical_reread_performed_by_root_metadata_helper':False,'independent_actual_boundary_review_accepted':False,'current_process_absence_observed':False,'ordinary_proof_or_audit_command_job_created':False,'gate_issued':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
raw=canonical(record);p=C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v1.json'
with p.open('xb')as f:f.write(raw)
print(json.dumps({'path':str(p),'sha256':hashlib.sha256(raw).hexdigest(),'checked_files':len(checked),'actual_full_preparation_accepted':True,'input_count':2833,'input_bytes_per_pass':1330047874,'prepared_result':record['preparation_result'],'history':record['history']}))
