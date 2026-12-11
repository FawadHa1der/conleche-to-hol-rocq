"""Finite final source/metadata checks. Never execute issuer, confirmer or collector."""
import ast,hashlib,json,re
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
O=E/'persistent-string-promotion-final-absence-root-launch-v6';H=E/'persistent-string-promotion-final-absence-source-setup-v6';OLD=E/'persistent-string-promotion-final-absence-root-launch-v5'
checked={};checks=[]
def check(name,value):assert value,name;checks.append(name)
def read(path,pin):
    raw=path.read_bytes();check('source/metadata pin '+str(path),hashlib.sha256(raw).hexdigest()==pin);checked[str(path)]=pin;return raw
def save(path,value):
    raw=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    with path.open('xb')as f:f.write(raw)
    return {'path':str(path),'sha256':hashlib.sha256(raw).hexdigest()}
builder=read(H/'build-launch-source.py','e15cd7c920d6a130d90b203227e2c968fd317aa93d178dc73b7cd0a22955c31f')
params=json.loads(read(H/'parameters.resolved.json','f26841f672985f542359d142f0f54df778c8eecefd52f80e10c790abca312a7a'))
source_pins={'issue-request.py':'7584a4970f26c79b4d705e36d9faf57a238c964a2ee58dbffb532550619fa0ca','confirm-scan.py':'9d428b6fbdb9425e96539b7cba1ec6480a2922a391964e79715627589383bb08'}
actual={name:read(O/name,pin)for name,pin in source_pins.items()}
ns={'ast':ast,'hashlib':hashlib,'json':json,'re':re,'Path':Path}
functions={'digest','validate_parameters','substitutions','render'}
nodes=[n for n in ast.parse(builder).body if isinstance(n,ast.Assign)or(isinstance(n,ast.FunctionDef)and n.name in functions)]
exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pure reviewed source renderer>','exec'),ns)
for name in source_pins:
    old=read(OLD/name,ns['BASELINES'][name]);expected,report=ns['render'](name,old,params)
    check(name+' exact generator rendering',expected==actual[name])
    check(name+' inverse substitutions recover full predecessor',report['inverse_substitution_byte_identical']is True)
    olddefs={n.name:ast.get_source_segment(old.decode(),n)for n in ast.parse(old).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
    newdefs={n.name:ast.get_source_segment(actual[name].decode(),n)for n in ast.parse(actual[name]).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
    check(name+' all helper functions byte identical',olddefs==newdefs)
    check(name+' helpers counts unchanged',len(newdefs)==(2 if name=='issue-request.py'else 4))
    check(name+' real capture and prepared hashes bound',params['actual_capture_acceptance_sha256']in actual[name].decode()and params['prepared_result_sha256']in actual[name].decode())
    compile(actual[name],'<source only, never executed>','exec')
collector=E/'persistent-string-promotion-final-absence-source-v5'
for name,pin in {'collector.py':'ac781ea80976f633c626eb8e9371ef618e73bf634cb5a9cc926ad2221f6f8ae4','command-template.json':'f7fcaff45f34b2ca5c5e5a6e1800ed0d3002afaf4e82824c971177c297ca285e','root-disposition-template.json':'a8fc8fb175832e55ee1f2254ab0bf192c121d083156790e1297c5dde2928df3c','terminal-collection-contract.json':'3ee789d75b380179fb5f8a2b0cafd1112ce7a2353e82240c10634697828ba031'}.items():read(collector/name,pin)
review_path=C/'persistent-string-promotion-final-absence-root-source-review-v5.json';review=json.loads(read(review_path,params['root_source_review_sha256']))
accepted_path=C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json';accepted=json.loads(read(accepted_path,params['actual_capture_acceptance_sha256']))
app_path=C/'persistent-string-promotion-capture-v8-source-applicability-root-review-v1.json';app_sha='c8df6b0312d81da02faaf77c90e1af7862b831f35333b3f6f7335271cc92b7cf';app=json.loads(read(app_path,app_sha))
check('real root source review clear',review['issuer']=='root'and review['source_review_passed']is True and review['blocking_findings']==[])
check('real root capture accepted',accepted['issuer']=='root'and accepted['actual_full_preparation_accepted']is True and accepted['actual_tool_terminal_collected']is True and accepted['actual_tool_terminal_exit_code']==0)
for label,value in [('collector review',review),('capture acceptance',accepted),('V8 applicability',app)]:check(label+' no proof or full-port authority',value['proof_acceptance']is value['full_port_complete']is False)
expected_prepared={'path':str(E/'persistent-string-promotion-boundary-bindings-v6/preparation-result.json'),'sha256':params['prepared_result_sha256']}
expected_history={'path':str(E/'persistent-string-promotion-boundary-bindings-v6/post-disposition-history.json'),'sha256':'f4ff46595461716b672b384ed4ebd099d2f0425e1ada183411a64e0c637f477f'}
check('capture acceptance binds real generated preparation result',accepted['preparation_result']==expected_prepared)
check('capture acceptance binds new generated history not support history',accepted['history']==expected_history)
check('current V8 applicability clearance',app['source_applicability_review_passed']is True and app['runtime_predicates_unchanged']is True)
check('V8 applicability pins unchanged collector and root review',app['checked_files'][str(collector/'collector.py')]==checked[str(collector/'collector.py')]and app['checked_files'][str(review_path)]==params['root_source_review_sha256'])
check('current selected V8 acceptance contract descriptor',app['selected_acceptance_contract']=={'path':str(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v8.json'),'sha256':'1a115ef74dc468cf4032004c5cb49a23b790a8990188e2264bb937fc329b8a3d'})
issue=actual['issue-request.py'].decode();confirm=actual['confirm-scan.py'].decode()
for name,text in [('issue exact fourteen-field/six-session preparation',"len(prepared)==14 and prepared['post_disposition_sessions']==[35992,46479,64642,72360,73700,87689]"),('issue exact ten-field activation','assert len(template)==10'),('issue strict doubled source hash route',"len(argv)==9 and argv[-1]is None and argv[6]==argv[7]==template['source']['sha256'] and argv[5]==template['source']['path']"),('issue unchanged command yield/output caps',"'yield_time_ms':1000,'max_output_tokens':50000")]:check(name,text in issue)
for name,text in [('confirm exact null-session/no-poll route',"assert collection['session_id']is None and collection['collections']==[]"),('confirm full strict terminal validator',"ns['validate_collection'](adapted,argv,outcome)"),('confirm raw row identity reparsed',"h['parse_fresh_proc_stat'](str(row['pid']),row['raw_stat'])"),('confirm chronology retained',"assert all(ns['utc'](a)<=ns['utc'](b)for a,b in zip(times,times[1:]))"),('confirm prepared source interface',"prepared=doc(col['PREPARED'],'"+params['prepared_result_sha256']+"')"),('confirm fresh review output','persistent-string-promotion-final-absence-root-actual-terminal-review-v3.json')]:check(name,text in confirm)
context={'schema':'persistent_string_promotion_final_absence_launch_v6_source_context_v1','collector_root_source_review':{'path':str(review_path),'sha256':params['root_source_review_sha256']},'actual_capture_root_acceptance':{'path':str(accepted_path),'sha256':params['actual_capture_acceptance_sha256']},'prepared_result_from_root_acceptance':expected_prepared,'prepared_history_from_root_acceptance':expected_history,'capture_v8_source_applicability_root_review':{'path':str(app_path),'sha256':app_sha},'selected_acceptance_contract':app['selected_acceptance_contract'],'independent_applicability_review':app['independent_review'],'prepared_result_or_history_independently_reread_here':False,'source_or_review_mutated':False,'actual_activation_or_scan_performed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
context_ref=save(O/'source-context.json',context)
checked[str(Path(__file__))]=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
result={'schema':'persistent_string_promotion_final_absence_launch_v6_final_source_checks_v1','checks':checks,'total':len(checks),'checked_source_and_metadata_files':dict(sorted(checked.items())),'source_context':context_ref,'actual_operational_source_executed':False,'actual_payload_or_process_reads':False,'actual_activation_or_scan_performed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
ref=save(O/'final-source-checks.json',result);print(json.dumps({'checks':len(checks),'checked_files':len(checked),'result':ref,'source_context':context_ref,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
