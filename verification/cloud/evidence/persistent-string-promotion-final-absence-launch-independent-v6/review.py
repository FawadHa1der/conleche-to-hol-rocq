"""Review frozen absence launch source and bounded accepted preparation metadata.

Only selected pure validation definitions and assert expressions are evaluated.
No target top-level code, issuer, confirmer, load_sources, scan or activation.
"""
import ast,copy,datetime,hashlib,json,re,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
O=E/'persistent-string-promotion-final-absence-root-launch-v6'
D=Path(__file__).parent
LIMIT=16*2**20;pins={};checks=[]
def sha(b):return hashlib.sha256(b).hexdigest()
def encode(d):return(json.dumps(d,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def read(p,h=None):
 p=Path(p);before=p.lstat();assert p.is_relative_to(C)and stat.S_ISREG(before.st_mode)and before.st_nlink==1 and before.st_size<=LIMIT and p.resolve()==p
 raw=p.read_bytes();after=p.lstat()
 for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'):assert getattr(before,k)==getattr(after,k)
 actual=sha(raw);assert h is None or actual==h,(str(p),actual,h)
 assert str(p)not in pins or pins[str(p)]==actual;pins[str(p)]=actual;return raw
def doc(p,h=None):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':pins[str(p)]}
def check(n,v):assert v,n;checks.append({'name':n,'passed':True})
def rejects(n,call):
 try:call()
 except (AssertionError,ValueError,TypeError,KeyError):check(n,True)
 else:raise AssertionError(n+' accepted')
def pure(raw,path,names,scope):
 nodes=[n for n in ast.parse(raw).body if isinstance(n,ast.FunctionDef)and n.name in names]
 assert {n.name for n in nodes}==set(names)
 exec(compile(ast.Module(body=nodes,type_ignores=[]),str(path),'exec',dont_inherit=True,optimize=0),scope);return scope

manifest=doc(O/'source-manifest.json','87e8098847ba23e0d394e314fd09ebc34b57cb1aec4abf14d10db930de66509b')
frozen=doc(O/'source-freeze.json','6f7d53a0bcb2d73bb3aa0346820fe0c38bd47f106b0aaa01eb94f8cebfc52216')
check('frozen exact21 source metadata pins',manifest['file_count']==len(manifest['files'])==21)
for p,h in manifest['files'].items():read(p,h)
check('frozen manifest pointer',frozen['manifest']==ref(O/'source-manifest.json'))
context=doc(O/'source-context.json','8d44fa6bee5edfc7fe1720b43e30d21628bd494ef64d3008ba4530f23defd12d')
issue=read(O/'issue-request.py','7584a4970f26c79b4d705e36d9faf57a238c964a2ee58dbffb532550619fa0ca')
confirm=read(O/'confirm-scan.py','9d428b6fbdb9425e96539b7cba1ec6480a2922a391964e79715627589383bb08')
check('freeze exact issue and confirm pointers',frozen['issue_source']==ref(O/'issue-request.py')and frozen['confirm_source']==ref(O/'confirm-scan.py'))
for rec in (manifest,frozen,context):
 for k in ('proof_acceptance','full_port_complete','execution_authorization'):check('source authority false '+rec['schema']+' '+k,rec[k]is False)

P=E/'persistent-string-promotion-boundary-bindings-v6'
prepared=doc(P/'preparation-result.json','2ddfd6407c5295ea7f1a729f906b8ca6d0e6dc5d4b54f374ac92f8ae480c412d')
history_raw=read(P/'post-disposition-history.json','f4ff46595461716b672b384ed4ebd099d2f0425e1ada183411a64e0c637f477f')
history=json.loads(history_raw)
S=E/'persistent-string-promotion-boundary-selection-v8-draft'
binding=doc(S/'boundary-bindings.draft.json','901088aa25be4a5260e53135d94b3afce3f78208e9354c1b53ae51fff488e5ac')
selected=doc(S/'history-selection.json','999e6049c5150e82ebf307b423ebbb3f2952a6f4d8435b70e16cbea17e0128a3')
accepted=doc(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json','b0855bf10f00e5787264921cbf4f040e18da320ae973ebc09008d8621c3b449a')
root_source=doc(C/'persistent-string-promotion-final-absence-root-source-review-v5.json','f290e12958238a7338126ba2ed887b47edc79e0861d41fa8268ec7db4e098206')
app=doc(C/'persistent-string-promotion-capture-v8-source-applicability-root-review-v1.json','c8df6b0312d81da02faaf77c90e1af7862b831f35333b3f6f7335271cc92b7cf')
apppeer=doc(context['independent_applicability_review']['path'],context['independent_applicability_review']['sha256'])
contract=doc(context['selected_acceptance_contract']['path'],context['selected_acceptance_contract']['sha256'])
check('root actual capture accepted exact retained successful session',accepted['issuer']=='root'and accepted['actual_full_preparation_accepted']is True and accepted['actual_tool_terminal_collected']is True and type(accepted['actual_tool_session'])is int and accepted['actual_tool_session']==51307 and type(accepted['actual_tool_terminal_exit_code'])is int and accepted['actual_tool_terminal_exit_code']==0)
check('root actual acceptance prepared and actual history exact',accepted['preparation_result']==ref(P/'preparation-result.json')and accepted['history']==ref(P/'post-disposition-history.json'))
check('source context binds real accepted metadata',context['actual_capture_root_acceptance']==ref(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json')and context['prepared_result_from_root_acceptance']==ref(P/'preparation-result.json')and context['prepared_history_from_root_acceptance']==ref(P/'post-disposition-history.json'))
check('source context retains correct read scope for author',context['prepared_result_or_history_independently_reread_here']is False)
check('actual prepared history exact encoded bytes',prepared['history']==history and encode(prepared['history'])==history_raw and prepared['history_ref']==ref(P/'post-disposition-history.json'))
check('actual history uses new binding timestamp',history['recorded_utc']==binding['recorded_utc'])
check('prepared seven jobs byte-field equivalent to binding',len(history['jobs'])==7 and history['jobs']==binding['post_disposition_jobs'])
check('seven jobs retain exact genuine null session', [j['session_id']for j in history['jobs']]==[72360,87689,35992,None,46479,73700,64642])
check('prepared history controls exactly42 retained',history['all_known_control_pids']==binding['all_known_control_pids']==prepared['required_absent_pids']==selected['control_pids']and len(prepared['required_absent_pids'])==42)
check('467 retained leader vectors exact',prepared['leaders']==selected['leaders']and len(prepared['leaders'])==467 and len({x['pgrp']for x in prepared['leaders']})==467)
check('six positive sessions exact and no invented null',prepared['post_disposition_sessions']==[35992,46479,64642,72360,73700,87689])
check('complete map only adds actual prepared history',len(binding['input_refs'])==7719 and prepared['complete_input_refs']=={**binding['input_refs'],str(P/'post-disposition-history.json'):pins[str(P/'post-disposition-history.json')]}and len(prepared['complete_input_refs'])==7720)
check('root counts join exact prepared closure',accepted['input_count']==7719 and accepted['complete_input_count_with_history']==7720 and accepted['input_bytes_per_pass']==1666193488)
for record in (accepted,prepared,history,root_source,app,apppeer):
 for k in ('proof_acceptance','full_port_complete'):check('bound metadata false '+record['schema']+' '+k,record[k]is False)
check('current collector root source review clear',root_source['issuer']=='root'and root_source['source_review_passed']is True and root_source['blocking_findings']==[])
check('current applicability clear without predicate changes',app['issuer']=='root'and app['source_applicability_review_passed']is True and app['blocking_findings']==[]and app['runtime_predicates_unchanged']is True)
check('applicability binds new acceptance contract and peer',app['selected_acceptance_contract']==context['selected_acceptance_contract']and app['independent_review']==context['independent_applicability_review'])
H=E/'persistent-string-promotion-final-absence-source-v5'
collector=read(H/'collector.py','ac781ea80976f633c626eb8e9371ef618e73bf634cb5a9cc926ad2221f6f8ae4')
check('source and applicability pin exact unchanged collector',root_source['source']==ref(H/'collector.py')and root_source['checked_files'][str(H/'collector.py')]==pins[str(H/'collector.py')]and app['checked_files'][str(H/'collector.py')]==pins[str(H/'collector.py')]and app['checked_files'][str(C/'persistent-string-promotion-final-absence-root-source-review-v5.json')]==pins[str(C/'persistent-string-promotion-final-absence-root-source-review-v5.json')])
params=doc(E/'persistent-string-promotion-final-absence-source-setup-v6/parameters.resolved.json','f26841f672985f542359d142f0f54df778c8eecefd52f80e10c790abca312a7a')
check('all three late bound params equal real accepted pins',params=={'root_source_review_sha256':pins[str(C/'persistent-string-promotion-final-absence-root-source-review-v5.json')],'actual_capture_acceptance_sha256':pins[str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json')],'prepared_result_sha256':pins[str(P/'preparation-result.json')]})

# Selected definitions only: each is a pure validator, no source loader/main.
rp=E/'persistent-string-promotion-recovery-gate-source-v10/recovery_operational_v10.py'
rr=read(rp,'424a4e0f78b1c93a16caa74087af226ab4819a2df175763dfd1c9c3ff2ff3685')
recovery=pure(rr,rp,('need','exact','same','utc','ref'),{'datetime':datetime,'Path':Path,'re':re})
lp=E/'launch-persistent-string-promotion-actual-v6.py'
legacy=pure(read(lp,'15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42'),lp,('require','integer','validate_leader','leader_union','exact_leaders'),{'same_json':recovery['same']})
tree=ast.parse(collector)
fields=ast.literal_eval(next(n.value for n in tree.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='PREPARATION_FIELDS'for t in n.targets)))
cs=pure(collector,H/'collector.py',('need','reference','validate_prepared'),{'PREPARATION_FIELDS':fields,'HISTORY':P/'post-disposition-history.json','json':json,'hashlib':hashlib})
vp=lambda p:cs['validate_prepared'](p,{},recovery,legacy)
check('unchanged collector pure prepared validator accepts actual metadata',vp(prepared)==(prepared['leaders'],prepared['required_absent_pids']))
mutations=[('missing leader',lambda p:p['leaders'].pop()),('missing control',lambda p:p['required_absent_pids'].pop()),('old four sessions',lambda p:p.__setitem__('post_disposition_sessions',[35992,46479,72360,87689])),('null positive session',lambda p:p['post_disposition_sessions'].append(None)),('tampered history job',lambda p:p['history']['jobs'].pop()),('missing actual history pin',lambda p:p['complete_input_refs'].pop(str(P/'post-disposition-history.json'))),('proof authority',lambda p:p.__setitem__('proof_acceptance',True)),('boolean control',lambda p:p['required_absent_pids'].__setitem__(0,True))]
for label,change in mutations:
 candidate=copy.deepcopy(prepared);change(candidate);rejects('pure validation rejects '+label,lambda candidate=candidate:vp(candidate))
ctree=ast.parse(confirm)
sync=[n for n in ctree.body if isinstance(n,ast.Assert)and ast.unparse(n.test)=="collection['session_id'] is None and collection['collections'] == []"]
check('single strict synchronous assertion preserved',len(sync)==1)
predicate=compile(ast.Module(body=sync,type_ignores=[]),'fictional-synchronous-collection-predicate','exec')
exec(predicate,{'collection':{'session_id':None,'collections':[]}});check('fictional synchronous shape accepted',True)
for value in ({'session_id':51307,'collections':[]},{'session_id':None,'collections':[{}]},{'session_id':0,'collections':[]}):
 rejects('synchronous predicate rejects '+repr(value),lambda value=value:exec(predicate,{'collection':value}))
savetree=next(n for n in ast.parse(issue).body if isinstance(n,ast.FunctionDef)and n.name=='save')
check('issuer saves true LF terminator not escaped text',any(isinstance(n,ast.Constant)and n.value=='\n'for n in ast.walk(savetree))and not any(isinstance(n,ast.Constant)and n.value=='\\n'for n in ast.walk(savetree)))
post=E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py'
read(post,'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3')
terminal=doc(H/'terminal-collection-contract.json','3ee789d75b380179fb5f8a2b0cafd1112ce7a2353e82240c10634697828ba031')
check('terminal full11 field contract preserved',len(terminal['collection_fields'])==11 and terminal['all_start_poll_terminal_returns_required']is True and terminal['terminal_exit_code_required']==0 and terminal['unchanged_post_validator']==ref(post))
check('confirmer reuses pinned full11 adapter',sum(isinstance(n,ast.Call)and isinstance(n.func,ast.Subscript)and isinstance(n.func.value,ast.Name)and n.func.value.id=='ns'and isinstance(n.func.slice,ast.Constant)and n.func.slice.value=='validate_collection'for n in ast.walk(ctree))==1)
check('confirmer and issuer output writes remain exclusive',all(isinstance(n.args[0],ast.Constant)and n.args[0].value=='xb'for t in (ast.parse(issue),ctree)for n in ast.walk(t)if isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute)and n.func.attr=='open'))
read(Path(__file__))
report={'schema':'persistent_string_promotion_final_absence_launch_independent_metadata_checks_v6','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'reviewer':'gen5_history_resume','source_review_passed':True,'blocking_findings':[],'issue_source':ref(O/'issue-request.py'),'confirm_source':ref(O/'confirm-scan.py'),'source_manifest':ref(O/'source-manifest.json'),'source_freeze':ref(O/'source-freeze.json'),'accepted_preparation':ref(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json'),'prepared_result':ref(P/'preparation-result.json'),'actual_prepared_history':ref(P/'post-disposition-history.json'),'current_applicability':ref(C/'persistent-string-promotion-capture-v8-source-applicability-root-review-v1.json'),'checked_files':dict(sorted(pins.items())),'checks':checks,'check_count':len(checks),'ordinary_jobs':7,'groups':467,'controls':42,'positive_sessions':[35992,46479,64642,72360,73700,87689],'complete_input_refs':7720,'prepared_json_metadata_independently_authenticated':True,'selected_input_payload_contents_read':False,'actual_capture_passes_independently_replayed':False,'selected_pure_validator_definitions_evaluated':True,'target_top_level_modules_imported':False,'issuer_or_confirmer_executed':False,'activation_or_scan_performed':False,'current_process_absence_observed':False,'gate_issued':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
raw=encode(report)
with(D/'metadata-source-checks.json').open('xb')as out:out.write(raw)
print(json.dumps({'report':{'path':str(D/'metadata-source-checks.json'),'sha256':sha(raw)},'check_count':len(checks),'checked_files':len(pins),'source_review_passed':True,'actual_scan_or_activation':False,'full_port_complete':False},sort_keys=True))
