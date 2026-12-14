import ast, datetime, hashlib, json, math, pathlib, shlex
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
O=pathlib.Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-root-launch-v11');A=pathlib.Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-v11');H=pathlib.Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-source-v10');D=pathlib.Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-bindings-v10');checked={}
def read(p,d=None):
    p=pathlib.Path(p);raw=p.read_bytes();s=hashlib.sha256(raw).hexdigest();assert d is None or s==d,(str(p),s,d);checked[str(p)]=s;return raw
def obj(p,d=None):return json.loads(read(p,d))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def canonical(v):return (json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
HISTORICAL_SUMMARY_SOURCE={'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-historical-representation-summary-source-v1/summary_contract.py', 'sha256': '016d30d8b3769ffb3e23ef0d97faa4b4f91880ac1a1aa70bbd5a6944fae68277'}
HISTORICAL_SUMMARY_POLICY={'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/fixed-policy-v4.json', 'sha256': 'de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43'}

def summary_need(value,message):
    if not value:raise ValueError(message)

def load_metadata_summary(read_raw,physical_pins):
    summary_need(type(physical_pins)is dict,'complete authenticated physical pin map')
    retained={}
    for value in (HISTORICAL_SUMMARY_SOURCE,HISTORICAL_SUMMARY_POLICY):
        summary_need(type(value)is dict and set(value)=={'path','sha256'},'exact fixed summary descriptor')
        path,sha=value['path'],value['sha256']
        summary_need(physical_pins.get(path)==sha,'summary implementation is an authenticated physical pin')
        raw=read_raw(value)
        summary_need(type(raw)is bytes and len(raw)<=16*2**20 and hashlib.sha256(raw).hexdigest()==sha,'exact bounded summary metadata bytes')
        retained[path]=raw
    path=HISTORICAL_SUMMARY_SOURCE['path']
    namespace={'__name__':'_exact_metadata_historical_summary_contract','__file__':path}
    exec(compile(retained[path],path,'exec',dont_inherit=True,optimize=0),namespace)
    summary_need(namespace['POLICY_SHA256']==HISTORICAL_SUMMARY_POLICY['sha256'],'exact fixed policy binding')
    return namespace,retained[HISTORICAL_SUMMARY_POLICY['path']]

def authenticated_inventory_sizes(subset,physical_pins,inventory):
    summary_need(type(subset)is dict and type(physical_pins)is dict and type(inventory)is dict,'authenticated pin and inventory maps')
    summary_need(set(inventory)==set(physical_pins),'complete authenticated inventory domain')
    sizes={}
    for path,sha in subset.items():
        summary_need(physical_pins.get(path)==sha,'original subset retains every physical hash')
        row=inventory[path]
        summary_need(type(row)is dict and row['path']==path and row['expected_sha256']==sha,'inventory row binds exact path and pin')
        size=row['identity']['size']
        summary_need(type(size)is int and size>=0,'authenticated primitive inventory size')
        sizes[path]=size
    return sizes

def validate_initial_preparation_summary(prepared,physical_pins,inventory,history_raw,read_raw):
    summary_need(prepared['schema']=='persistent_string_promotion_v13_boundary_preparation_v1','exact original V13 preparation schema')
    history_ref=prepared['history_ref'];path,sha=history_ref['path'],history_ref['sha256']
    summary_need(path not in physical_pins,'initial capture reserves one generated history slot')
    complete={**physical_pins,path:sha}
    summary_need(type(prepared['complete_input_refs'])is dict and prepared['complete_input_refs']==complete,'exact original inputs plus generated history')
    summary_need(type(history_raw)is bytes and hashlib.sha256(history_raw).hexdigest()==sha,'same authenticated generated history bytes')
    sizes=authenticated_inventory_sizes(physical_pins,physical_pins,inventory)
    sizes[path]=len(history_raw)
    summary,policy_raw=load_metadata_summary(read_raw,complete)
    summary['validate_summary'](prepared['historical_representation'],policy_raw=policy_raw,phase_mode='prepare-only',physical_pins=complete,physical_sizes=sizes)

def validate_writer_summary_metadata(original,binding,materialized,physical_pins,inventory,read_raw):
    summary_need(original['schema']=='persistent_string_promotion_v13_boundary_preparation_v1','exact original V13 preparation schema')
    history_ref=original['history_ref']
    original_pins={**binding['input_refs'],history_ref['path']:history_ref['sha256']}
    summary_need(type(original['complete_input_refs'])is dict and original['complete_input_refs']==original_pins,'original complete input map is exact binding plus history')
    old_sizes=authenticated_inventory_sizes(original_pins,physical_pins,inventory)
    all_sizes=authenticated_inventory_sizes(physical_pins,physical_pins,inventory)
    summary,policy_raw=load_metadata_summary(read_raw,physical_pins)
    summary['validate_summary'](original['historical_representation'],policy_raw=policy_raw,phase_mode='prepare-only',physical_pins=original_pins,physical_sizes=old_sizes)
    summary_need(type(materialized)is dict and type(materialized.get('checked_boundary'))is dict,'materialized checked boundary object')
    final_summary=materialized['checked_boundary']['historical_representation']
    summary['validate_summary'](final_summary,policy_raw=policy_raw,phase_mode='prepare+validate',physical_pins=physical_pins,physical_sizes=all_sizes)
    return final_summary

collection=obj(O/'tool-terminal-collection.json');outcome=obj(A/'outcome.json')
request_path=C/'persistent-string-promotion-boundary-preparation-root-disposition-v11.json';request=obj(request_path)
template=obj(H/'command-template.json','a986dbb34a780944f893e7cd458b2d12fd0b92c0875e7015c483ff26f8e76a8a');argv=template['argv'];assert argv[-1]is None;argv[-1]=checked[str(request_path)]
assert collection['schema']=='persistent_string_promotion_boundary_preparation_actual_tool_terminal_collection_v1'
post=E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py';source=read(post,'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3')
names=set('require canon same strict_json integer utc no_acceptance validate_collection'.split());nodes=[n for n in ast.parse(source).body if isinstance(n,ast.FunctionDef)and n.name in names];assert {n.name for n in nodes}==names
ns={'ROOT':str(R),'json':json,'math':math,'datetime':datetime,'shlex':shlex};exec(compile(ast.Module(body=nodes,type_ignores=[]),str(post),'exec'),ns)
adapted=dict(collection);adapted['schema']='hol_remaining100_completed_audit_actual_tool_terminal_collection_v1';ns['validate_collection'](adapted,argv,outcome)
assert collection['start']==obj(O/'start.json')
for index,poll in enumerate(collection['collections'],1):assert poll==obj(O/('poll-%03d.json'%index))
assert obj(O/'command-request.json')['arguments']==collection['start']['arguments']
contract=obj(H/'terminal-collection-contract.json','d39469d49773ef8b7f5548703e871023fa1c663ded281aa5e80351b61f3e48bc')
assert set(outcome)==set(contract['successful_outcome_fields'])and set(outcome['files'])==set(contract['successful_file_keys'])
assert outcome['error']is None and outcome['traceback']is None and outcome['failure_observation']is None
assert outcome['full_production_prepare_returned']is True and outcome['fixed_outputs_complete']is True
assert outcome['captured_input_count']==outcome['second_full_read_count']==outcome['final_identity_check_count']==15721
assert all(type(outcome[k]) is int for k in ('captured_input_count','second_full_read_count','final_identity_check_count','captured_input_bytes'))
assert outcome['captured_input_bytes']==1879160269
assert outcome['source_arguments']==[argv[5],argv[7],argv[8]] and outcome['root_request']==ref(request_path)
assert all(outcome[k]is False for k in ('gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'))
for descriptor in outcome['files'].values():read(descriptor['path'],descriptor['sha256'])
binding_path=E/'persistent-string-promotion-boundary-selection-v11-draft/boundary-bindings.draft.json';binding=obj(binding_path,'77419c40ae666bcf0864a5d138fe36d1bae08aa4ea6b9ba9f1bb8b0e89796011');pins=binding['input_refs']
assert pins==obj(A/'declared-input-refs.json')==obj(A/'checked-input-refs.json')
inventory_ref=outcome['files']['inventory'];assert inventory_ref['path']==str(A/'input-inventory.json')
inventory=obj(A/'input-inventory.json',inventory_ref['sha256']);assert set(inventory)==set(pins)
for journal in ('first-pass.jsonl','second-pass.jsonl'):
    rows=[json.loads(line)for line in read(A/journal).splitlines()];assert len(rows)==15721 and [row['path']for row in rows]==sorted(pins)
    total=0
    for row in rows:
        p=row['path'];inv=inventory[p];assert row['completed']is True and row['error']is None
        assert row['observed_sha256']==row['expected_sha256']==pins[p]
        assert canonical(row['identity'])==canonical(inv['identity']) and canonical(row['ancestors'])==canonical(inv['ancestors'])
        assert type(row['bytes_observed']) is int and type(inv['identity']['size']) is int and row['bytes_observed']==inv['identity']['size'];total+=row['bytes_observed']
    assert total==1879160269
prepared_ref=outcome['files']['preparation_result'];history_ref=outcome['files']['history']
assert prepared_ref['path']==str(D/'preparation-result.json')and history_ref['path']==str(D/'post-disposition-history.json')
prepared_raw=read(D/'preparation-result.json',prepared_ref['sha256']);history_raw=read(D/'post-disposition-history.json',history_ref['sha256'])
prepared=json.loads(prepared_raw);history=json.loads(history_raw)
assert set(prepared)==set('schema history history_ref complete_input_refs leaders required_absent_pids latest_history_utc post_disposition_sessions archive_representation historical_representation physical_identity_or_current_absence_observed gate_issued compiler_launch_authorized proof_acceptance full_port_complete'.split())
assert prepared['schema']=='persistent_string_promotion_v13_boundary_preparation_v1'
assert canonical(prepared['history'])==canonical(history) and prepared['history_ref']==ref(D/'post-disposition-history.json')
assert read(D/'post-disposition-history.json')==canonical(history) and read(D/'preparation-result.json')==canonical(prepared)
assert prepared['complete_input_refs']=={**pins,str(D/'post-disposition-history.json'):checked[str(D/'post-disposition-history.json')]}
assert canonical(history['jobs'])==canonical(binding['post_disposition_jobs']) and canonical(history['all_known_control_pids'])==canonical(binding['all_known_control_pids'])
assert history['recorded_utc']==binding['recorded_utc'] and history['root_disposition']==binding['auditor_bundle']['root_disposition']
assert history['all_jobs_since_disposition_listed']is True and history['all_command_receipts_listed']is True
assert canonical(prepared['post_disposition_sessions'])==canonical([20696, 35992, 42707, 46293, 46479, 48634, 64642, 70628, 72360, 73700, 87576, 87689]) and len(prepared['leaders'])==704
assert canonical(prepared['required_absent_pids'])==canonical(sorted(binding['all_known_control_pids']))and len(prepared['required_absent_pids'])==68
assert all(prepared[k]is False for k in ('physical_identity_or_current_absence_observed','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'))
selected_history=obj(E/'persistent-string-promotion-boundary-selection-v11-draft/history-selection.json','856f935f25a1df8543a539df8fb6598a661847c9a7f25d5e9b51be06ba18caa7')
assert canonical(prepared['leaders'])==canonical(selected_history['leaders'])
assert canonical(prepared['required_absent_pids'])==canonical(selected_history['control_pids'])
validate_initial_preparation_summary(prepared,pins,inventory,history_raw,lambda value:read(pathlib.Path(value['path']),value['sha256']))
for descriptor in request.values():
    if type(descriptor)is dict and set(descriptor)=={'path','sha256'}:read(descriptor['path'],descriptor['sha256'])
metadata=obj(A/'metadata-capture.json')
for row in metadata:
    assert row['completed']is True and row['error']is None
    assert row['observed_sha256']==row['expected_sha256']==checked[row['path']]
assert ns['utc'](request['issued_utc'])<=ns['utc'](outcome['started_utc'])<=ns['utc'](outcome['finished_utc'])
acceptance_contract=obj(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v11.json','b33043cebc2454deb1bb8234106db69559dff7f6400c7526676c1d63cc09efea')
read(pathlib.Path(__file__).resolve())
record={'schema':'persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_files':dict(sorted(checked.items())),'actual_tool_terminal_collected':True,'actual_tool_session':collection['session_id'],'actual_tool_terminal_exit_code':0,'actual_full_preparation_accepted':True,'exact_reviewed_dispatch_and_full_collection_verified':True,'both_complete_input_pass_journals_verified':True,'input_count':15721,'input_bytes_per_pass':1879160269,'complete_input_count_with_history':15722,'preparation_result':ref(D/'preparation-result.json'),'history':ref(D/'post-disposition-history.json'),'tool_terminal_collection':ref(O/'tool-terminal-collection.json'),'independent_physical_reread_performed_by_root_metadata_helper':False,'independent_actual_boundary_review_accepted':False,'current_process_absence_observed':False,'ordinary_proof_or_audit_command_job_created':False,'gate_issued':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
assert set(record)==set(acceptance_contract['exact_fields']) and len(record)==24
assert acceptance_contract['future_record_path']==str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v8.json')
for key in ('history','preparation_result','tool_terminal_collection'):assert record[key]['path']==acceptance_contract[key+'_path']
assert all(record[k] is True for k in acceptance_contract['required_true_fields']) and all(record[k] is False for k in acceptance_contract['required_false_fields'])
assert type(record['actual_tool_terminal_exit_code']) is int and (record['actual_tool_session'] is None or type(record['actual_tool_session']) is int)
assert ns['utc'](outcome['finished_utc'])<=ns['utc'](collection['recorded_utc'])<=ns['utc'](record['recorded_utc'])
raw=canonical(record);p=C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v8.json'
with p.open('xb')as f:f.write(raw)
print(json.dumps({'path':str(p),'sha256':hashlib.sha256(raw).hexdigest(),'checked_files':len(checked),'actual_full_preparation_accepted':True,'input_count':15721,'input_bytes_per_pass':1879160269,'prepared_result':record['preparation_result'],'history':record['history']}))
