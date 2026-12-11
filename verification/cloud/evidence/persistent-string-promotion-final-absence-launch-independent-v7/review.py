"""Final bounded absence-launch source review. Never executes issuer/confirmer/scanner."""
import argparse,ast,datetime,hashlib,json,re
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
O=E/'persistent-string-promotion-final-absence-root-launch-v7'
OLD=E/'persistent-string-promotion-final-absence-root-launch-v6'
SETUP=E/'persistent-string-promotion-final-absence-source-setup-v7'
PREV=E/'persistent-string-promotion-final-absence-source-setup-independent-v7'
OWN=E/'persistent-string-promotion-final-absence-launch-independent-v7'
D=E/'persistent-string-promotion-boundary-bindings-v7'
p=argparse.ArgumentParser();p.add_argument('--manifest',required=True);p.add_argument('--manifest-sha',required=True);p.add_argument('--freeze',required=True);p.add_argument('--freeze-sha',required=True);args=p.parse_args()
checked={};checks=[]
def ck(ok,label):
 assert ok,label
 checks.append(label)
def read(p,sha=None):
 b=Path(p).read_bytes();d=hashlib.sha256(b).hexdigest();ck(sha is None or sha==d,'SHA '+str(p));checked[str(p)]=d;return b
def doc(p,sha=None):return json.loads(read(p,sha))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def canon(v):return json.dumps(v,sort_keys=True,separators=(',',':'),allow_nan=False)
def save(p,v):
 b=(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
old_envelope=doc(C/'persistent-string-promotion-final-absence-launch-independent-source-review-v6.json','2581e2b70b2b64cd7af17601a7470c92c2c7c011717ef945f1dc4ed0387911a5')
prior=doc(PREV/'review.json','3cc6268eb71cf99d6a0e5b8e8a9511d5858e01e5b440ac9df2ea8d262a0f7a30')
pm=doc(PREV/'manifest.json','049377a3f2e47abb969c45167f9162d02c4080b5098af89117f2c9f104ddb6c1')
pf=doc(PREV/'freeze.json','50e4771c85a854fda03a800db950e3e29fdbf98c579877d3a41ed0f3121591ef')
ck(prior['generator_review_passed']is True and prior['blocking_findings']==[],'frozen independent generator review clear')
ck(pf['manifest']==ref(PREV/'manifest.json')and pf['review']==ref(PREV/'review.json'),'prior freeze joins')
for p,d in pm['files'].items():ck(len(read(p,d['sha256']))==d['bytes'],'finite prior packet bytes')
am=doc(args.manifest,args.manifest_sha);af=doc(args.freeze,args.freeze_sha)
ck(any(v==ref(Path(args.manifest))for v in af.values()),'author freeze binds exact manifest')
files=am.get('files',am.get('checked_files'))
ck(type(files)is dict and len(files)>0,'closed author finite map')
for p,d in files.items():
 if type(d)is str:read(p,d)
 else:
  ck(d['path']==p,'author descriptor path');b=read(p,d['sha256'])
  if 'bytes'in d:ck(len(b)==d['bytes'],'author descriptor bytes')
pars=doc(SETUP/'concrete-source-v1/parameters.json','7bd01d487d798e8e4fb5b4ed78d833dba2ebded0acc5a030240f273721216c87')
ck(pars=={'root_source_review_sha256':'898cc35d82679aaffcc5a79a75dbc7ce1c89eb5143f41a9f50362ed14689fc3a','actual_capture_acceptance_sha256':'a2634904ebae164578a9bda4dcc2e1233d8fae5b1c33dc98ade8ba56fdcc5db1','prepared_result_sha256':'17c55c7691eb3e40f272f3ddd073c0bb3cecabbc3250f527e3c1d10c7a74dc09'},'three real concrete parameters')
gen=read(SETUP/'build-launch-source.py','5eedadea2ecd4adb785d65e966c76b33cb3a50b1092b93e2ef6a2502f6b48281')
tree=ast.parse(gen);names={'digest','encode','validate_parameters','substitutions','render'}
nodes=[n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name in names];ck({n.name for n in nodes}==names,'selected pure generator definitions only')
ns={'ast':ast,'hashlib':hashlib,'json':json,'re':re}
for n in tree.body:
 if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in ('BASELINES','PARAMETERS'):ns[n.targets[0].id]=ast.literal_eval(n.value)
exec(compile(ast.Module(body=nodes,type_ignores=[]),'<selected-pure-renderer>','exec'),ns)
expected_shas={'issue-request.py':'ff9efb625331a157ea05317a10a0efc0cdf9b4e18da7c9309fb9dc69e2a522b0','confirm-scan.py':'0ae046ce309591f2f8f0f326fbcaa62cac7c8a7c9d08358f6bdbff13120a0e6a'}
conservation={};helper_count=0
for n,d in expected_shas.items():
 b=read(OLD/n,ns['BASELINES'][n]);actual=read(O/n,d);expected,info=ns['render'](n,b,pars)
 ck(actual==expected,'exact reviewed generator output '+n)
 changes=ns['substitutions'](n,pars);inverse=actual.decode()
 for old,new in reversed(list(changes.items())):inverse=inverse.replace(new,old)
 ck(inverse.encode()==b,'independent inverse complete byte equality '+n)
 ck(ast.dump(ast.parse(inverse),include_attributes=False)==ast.dump(ast.parse(b),include_attributes=False),'complete inverse AST equality '+n)
 bd={x.name:ast.get_source_segment(b.decode(),x)for x in ast.parse(b).body if isinstance(x,(ast.FunctionDef,ast.ClassDef))}
 ad={x.name:ast.get_source_segment(actual.decode(),x)for x in ast.parse(actual).body if isinstance(x,(ast.FunctionDef,ast.ClassDef))}
 ck(set(bd)==set(ad),'definition names unchanged '+n)
 for key in bd:ck(bd[key]==ad[key],'helper bytes unchanged '+n+':'+key);helper_count+=1
 ck(len(changes)==(13 if n=='issue-request.py'else 9),'only allowed literal substitution keys '+n)
 conservation[n]=info
generation=doc(O/'source-generation.json')
ck(generation['parameters']==ref(SETUP/'concrete-source-v1/parameters.json'),'generation parameter descriptor')
ck(generation['sources']=={n:ref(O/n)for n in expected_shas},'generation exact source descriptors')
ck(generation['conservation']==conservation,'author conservation matches independent rerender')
ck(all(generation[k]is False for k in ('actual_request_issued','actual_scan_performed','source_review_clearance_claimed','execution_authorization','proof_acceptance','full_port_complete')),'generation no actual authority')
rootpath=C/'persistent-string-promotion-final-absence-root-source-review-v6.json'
root=doc(rootpath,pars['root_source_review_sha256'])
ck(root['source_review_passed']is True and root['blocking_findings']==[],'current collector root clearance')
contractpath=E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v9.json'
contract=doc(contractpath,'c1ee8589d378819348a9ef8636e57e041a3674981dcb237ee54c0b80541fb231')
ck(root['current_acceptance_contract']==ref(contractpath),'collector clearance binds current V9 contract')
ap=C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json'
accept=doc(ap,pars['actual_capture_acceptance_sha256'])
ck(set(accept)==set(contract['exact_fields']),'accepted exact V9 field contract')
ck(accept['schema']==contract['future_record_schema']and accept['issuer']=='root','accepted current schema and root')
ck(all(accept[k]is True for k in contract['required_true_fields']),'accepted required completed preparation facts')
ck(all(accept[k]is False for k in contract['required_false_fields']),'accepted authority exclusions')
ck(type(accept['actual_tool_terminal_exit_code'])is int and accept['actual_tool_terminal_exit_code']==0,'actual primitive zero preparation terminal')
prepared=doc(D/'preparation-result.json',pars['prepared_result_sha256'])
hr=read(D/'post-disposition-history.json','a7e86a942bd95309e02c330f6e582288865d738ddcb340b30abd840887b01dab');history=json.loads(hr)
ck(accept['preparation_result']==ref(D/'preparation-result.json')and accept['history']==ref(D/'post-disposition-history.json'),'accepted preparation and history exact joins')
ck(prepared['history_ref']==ref(D/'post-disposition-history.json')and canon(prepared['history'])==canon(history),'prepared embedded complete history')
ck((json.dumps(history,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()==hr,'prepared history canonical bytes exact')
ck(prepared['complete_input_refs'][str(D/'post-disposition-history.json')]==checked[str(D/'post-disposition-history.json')],'generated history complete-map pin')
ck(len(prepared)==14 and prepared['schema']=='persistent_string_promotion_v8_boundary_preparation_v1','closed14 prepared result')
ck(len(prepared['complete_input_refs'])==accept['complete_input_count_with_history']==13201 and accept['input_count']==13200,'declared complete count with history')
ck(all(type(p)is str and type(d)is str and re.fullmatch('[0-9a-f]{64}',d)for p,d in prepared['complete_input_refs'].items()),'declared input map typed metadata only; entries not dereferenced')
sessions=[20696,35992,42707,46293,46479,64642,70628,72360,73700,87689]
ck(canon(prepared['post_disposition_sessions'])==canon(sessions),'exact positive sessions')
ck(type(prepared['leaders'])is list and len(prepared['leaders'])==585,'585 prepared leader groups')
ck(len({x['pgrp']for x in prepared['leaders']})==585,'unique group identifiers')
ck(all(type(x[k])is int and x[k]>0 for x in prepared['leaders']for k in ('pid','pgrp','start_ticks')),'primitive positive leader identity metadata')
pids=prepared['required_absent_pids']
ck(type(pids)is list and len(pids)==59 and pids==sorted(set(pids))and all(type(x)is int and x>0 for x in pids),'59 exact typed sorted control PIDs')
ck(history['all_known_control_pids']==pids,'complete prepared history control union')
ck(history['issuer']=='root'and history['all_jobs_since_disposition_listed']is True and history['all_command_receipts_listed']is True,'root-prepared closed history assertions')
prefixpath=E/'persistent-string-promotion-generation6-completed-history-prefix-v3/history.json'
prefix=doc(prefixpath,'e7e6c9947258fc5e18eaa69b96161601c90100591c972bf0a95c39936bb50cb5')
ck(len(history['jobs'])==11 and canon(history['jobs'])==canon(prefix['jobs']),'eleven prior reviewed job rows exactly retained')
ck(canon(prefix['all_known_control_pids'])==canon(pids),'completed prefix control union exact')
ck([(i,len(j['receipt_refs']))for i,j in enumerate(history['jobs'])if j['session_id']is None]==[(3,1)],'genuine null-session job and its one receipt retained')
ck(sorted(j['session_id']for j in history['jobs']if j['session_id']is not None)==sessions,'all positive sessions exactly represented')
ck(sum(len(j['receipt_refs'])for j in history['jobs'])==351,'351 listed receipts retained; 234 baseline leaders separate')
ck(prepared['latest_history_utc']==history['recorded_utc'],'prepared history timestamp exact')
ck(all(prepared[k]is False for k in ('physical_identity_or_current_absence_observed','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete')),'preparation remains non-absence and no proof authority')
for name in ('issue-request.py','confirm-scan.py'):
 s=read(O/name).decode();ck("scan_age_limit"not in s,'no added scan age guard '+name)
confirm=read(O/'confirm-scan.py').decode()
ck("collection['session_id']is None and collection['collections']==[]"in confirm and "ns['validate_collection'](adapted,argv,outcome)"in confirm,'strict synchronous full11 route retained')
ck("parse_fresh_proc_stat"in confirm and "assert canon(absence)==canon(expected)"in confirm,'full raw scan reparsing and equality retained')
read(Path(__file__))
details={'schema':'persistent_string_promotion_final_absence_launch_independent_details_v7','checks':checks,'check_count':len(checks),'helper_byte_comparisons':helper_count,'source_conservation':conservation,'checked_files':dict(sorted(checked.items())),'scope':'Only source and bounded JSON metadata read. No operational top-level modules, issuers, confirmers, scanner, current process state or declared payload-map entries executed/read. Root acceptance and full prepared-history bytes authenticated, not independently replayed capture. Current-source applicability is collector root review 898cc plus V9 contract, not historical V8 external applicability.','no_current_absence_claim':True,'proof_acceptance':False,'full_port_complete':False}
detailref=save(OWN/'metadata-source-checks.json',details)
record=dict(old_envelope)
record.update({'schema':'persistent_string_promotion_final_absence_launch_independent_source_review_v7','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'reviewer':'held_draft_independent','actual_preparation_acceptance':ref(ap),'checked_files':dict(sorted({**checked,detailref['path']:detailref['sha256']}.items())),'complete_input_refs':13201,'confirm_source':ref(O/'confirm-scan.py'),'control_pids':59,'current_source_applicability':ref(rootpath),'details':detailref,'helper_conservation':ref(PREV/'review.json'),'helper_conservation_checks':helper_count,'issue_source':ref(O/'issue-request.py'),'metadata_and_pure_predicate_checks':len(checks),'ordinary_jobs':11,'positive_sessions':sessions,'post_disposition_history':ref(D/'post-disposition-history.json'),'prepared_result':ref(D/'preparation-result.json'),'source_freeze':ref(Path(args.freeze)),'source_manifest':ref(Path(args.manifest)),'supporting_freeze':ref(PREV/'freeze.json'),'supporting_manifest':ref(PREV/'manifest.json'),'worker_groups':585})
record['checked_files_scope']=details['scope']
ck(set(record)==set(old_envelope),'exact predecessor canonical field set')
ck(all(record[k]is False for k in ('actual_activation_issued','actual_full_preparation_accepted','actual_process_scan_performed','compiler_launch_authorized','current_process_absence_observed','execution_authorization','full_port_complete','gate_issued','issuer_or_confirmer_executed','proof_acceptance','selected_input_payload_contents_read','target_top_level_modules_imported')),'all review authority exclusions preserved')
rp=C/'persistent-string-promotion-final-absence-launch-independent-source-review-v7.json'
rr=save(rp,record)
print(json.dumps({'review':rr,'details':detailref,'checks':len(checks),'checked_files':len(record['checked_files']),'source_review_passed':True,'full_port_complete':False},sort_keys=True))

