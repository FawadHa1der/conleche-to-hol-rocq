"""Static source and pure retained-metadata successor checks. Never calls any filesystem/archive/launcher helper."""
import ast,copy,hashlib,json,re
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';A=E/'persistent-string-promotion-generation4-preservation-source-v1';B=E/'persistent-string-promotion-generation4-preservation-source-v2';H=Path(__file__).parent
checked={};checks=[]
def raw(p,h):
    p=Path(p);assert 0<=p.stat().st_size<=64*2**20;b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==h,str(p);checked[str(p)]=h;return b
def doc(p,h):return json.loads(raw(p,h))
def yes(name,value):assert value,name;checks.append({'name':name,'expected':'pass','passed':True})
def no(name,fn):
    try:fn()
    except (ValueError,RuntimeError,AssertionError,KeyError,TypeError)as e:checks.append({'name':name,'expected':'refuse','passed':True,'error_type':type(e).__name__,'error':str(e)})
    else:raise AssertionError(name+' unexpectedly accepted')
oldraw=raw(A/'worker.py','29b8c64d8e1484392c6e322278664f100aeac55b60a05087ea9684a6b342d180');newraw=raw(B/'worker.py','08c99863cd63ea8039f6e55cb6ae6a8022cbf4ac1996804869d6872de5037d89')
old={'__name__':'_pure_v1','__file__':str(A/'worker.py')};new={'__name__':'_pure_v2','__file__':str(B/'worker.py')}
exec(compile(oldraw,str(A/'worker.py'),'exec'),old);exec(compile(newraw,str(B/'worker.py'),'exec'),new)
ot,nt=ast.parse(oldraw),ast.parse(newraw);dump=lambda n:ast.dump(n,include_attributes=False)
pin_assignment=lambda n:isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='PINS'for t in n.targets)
yes('only PINS assignment changes in entire worker AST',[dump(n)for n in ot.body if not pin_assignment(n)]==[dump(n)for n in nt.body if not pin_assignment(n)])
od={n.name:n for n in ot.body if isinstance(n,ast.FunctionDef)};nd={n.name:n for n in nt.body if isinstance(n,ast.FunctionDef)}
for name,n in od.items():yes('unchanged function AST '+name,dump(n)==dump(nd[name]))
canonical=R/'rocq/AguaLArenaPoolCopy0Loop.v';canonical_sha='5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f'
yes('canonical SOURCE now present exact5bad',new['SOURCE']==canonical and new['PINS'][canonical]==canonical_sha)
yes('staged and canonical exact same pinned old source',new['PINS'][new['BUILD']/canonical.name]==new['PINS'][canonical])
yes('all266 V1 pins retained byte-identically',all(new['PINS'].get(p)==h for p,h in old['PINS'].items())and len(old['PINS'])==266)
control=doc(B/'complete-control-pins.json','f3bd7d197b4dbc969f27f277e75f08e55b8cdd920369614d975ecfb8e9dfed79')
yes('worker complete1043control-map equality',{str(p):h for p,h in new['PINS'].items()}==control and len(control)==1043)
yes('canonical explicit pin labels and SHA256 syntax',all(p.startswith('/')and str(Path(p))==p and '..'not in Path(p).parts and re.fullmatch('[0-9a-f]{64}',h)for p,h in control.items()))
template=doc(E/'persistent-string-promotion-gate-materialization-source-v1/guard-command-template.json','9a503df6d5db5c1e4ea3d55101b4962553df06f7f6f0fb543896663186946311');argv=template['argv']
subscripts=[n for n in ast.walk(nt)if isinstance(n,ast.Subscript)and isinstance(n.value,ast.Name)and n.value.id=='PINS']
yes('all four direct PINS subscripts enumerated',len(subscripts)==4)
for n in subscripts:
    key=eval(compile(ast.Expression(n.slice),'<pure direct PINS key>','eval'),{**new,'argv':argv})
    yes('defined direct pin lookup '+ast.unparse(n),key in new['PINS'])
fixed_paths=[new['SOURCE'],new['BUILD']/new['SOURCE'].name,new['FAILED'],new['BUILD']/'partial-extension-result.json',new['COLLECTION'],new['OUTER']/'outer-outcome.json',new['TEMPLATE'],new['OUTER']/'preflight.json',new['HISTORY']]
yes('all nine fixed metadata/source-read anchors pinned',all(p in new['PINS']for p in fixed_paths))
def canonical_check(pins):assert pins.get(canonical)==canonical_sha and pins.get(new['BUILD']/canonical.name)==canonical_sha
no('V1 missing canonical source reproduces refusal',lambda:canonical_check(old['PINS']))
missing=dict(new['PINS']);missing.pop(canonical);no('V2 canonical pin omission refuses',lambda:canonical_check(missing))
wrong=dict(new['PINS']);wrong[canonical]='f'*64;no('V2 canonical digest substitution refuses',lambda:canonical_check(wrong))
failure=doc(C/'persistent-string-promotion-generation4-preservation-attempt01-root-failure-v1.json','1d8a6f85ac59f4156016309cbe2c7aec9c4cc6f5459d4a9bfafc1b544fb6b0c5')
copies={original:raw(v['path'],v['sha256'])for original,v in failure['retained_attempt_files'].items()}
receipt_path=next(p for p in copies if p.endswith('/receipt.json'));receipt=json.loads(copies[receipt_path]);request=json.loads(copies[receipt_path.removesuffix('receipt.json')+'request.json']);log=copies[receipt_path.removesuffix('receipt.json')+'command.log'].decode()
yes('exact failed supervised worker receipt exit1',receipt['status']=='command_failed'and type(receipt['exit_code'])is int and receipt['exit_code']==1 and receipt['proof_acceptance']is False and receipt['full_port_complete']is False)
yes('exact canonical SOURCE KeyError retained',"KeyError: PosixPath('/workspace/conleche-to-hol-rocq/rocq/AguaLArenaPoolCopy0Loop.v')"in log)
yes('all1028 failed job input pins included',len(receipt['inputs'])==1028 and all(control.get(p)==h for p,h in receipt['inputs'].items()))
for original,v in failure['retained_attempt_files'].items():yes('failed attempt original/copy preserved '+Path(original).name,control.get(original)==v['sha256']and control.get(v['path'])==v['sha256'])
yes('new leader exact receipt identity',failure['worker_leader']==receipt['leader']=={'pid':87178,'pgrp':87178,'ppid':87175,'rss_bytes':0,'start_ticks':3237485,'state':'R'})
oldhistory=doc(A/'history.json','da6e07d00c6f1b8f022d90d716c8e216bfa374f8fe73e1db2ea53608a3ce9e9f');admission=doc(B/'admission-history.json','4a30702f95dda1e7647a9d2942d6c76e0929981df0e1922b33ca0ba94494409a');recipe=doc(B/'launch-recipe.json','6f94128892e8c996e822b0db07c5895427545efd2a01e480d36ce9f78c28e4dd');oldrecipe=doc(A/'launch-recipe.json','e35bdef201dfc2511f25719981f174b23f1017847ffc10c18e62fe166f7eb0d9')
oldhistory_ref={'path':str(A/'history.json'),'sha256':'da6e07d00c6f1b8f022d90d716c8e216bfa374f8fe73e1db2ea53608a3ce9e9f'}
yes('worker original proof-history path/digest349/25 unchanged',new['HISTORY']==old['HISTORY']==Path(oldhistory_ref['path'])and new['PINS'][new['HISTORY']]==oldhistory_ref['sha256']and len(oldhistory['leaders'])==349 and len(oldhistory['required_absent_pids'])==25)
yes('admission old proof-history reference retained separately',admission['failed_proof_history']==recipe['failed_proof_history']==oldhistory_ref)
canon=lambda v:json.dumps(v,sort_keys=True,separators=(',',':'))
yes('admission exact350 complete leader union',len(admission['leaders'])==350 and {canon(v)for v in admission['leaders']}=={canon(v)for v in oldhistory['leaders']+[receipt['leader']]})
yes('admission new worker identity and all4 raw controls exact',admission['new_worker_leader']==receipt['leader']and admission['additional_control_rows']==failure['additional_control_rows'])
new_controls={r['pid']for r in failure['additional_control_rows']};yes('four controls derived from raw rows',new_controls=={87171,87173,87174,87175})
for row in failure['additional_control_rows']:
    pid,tail=row['raw_stat'].split(' (',1);parts=tail.rsplit(') ',1)[1].split();yes('raw control parse '+pid,(int(pid),parts[0],int(parts[1]),int(parts[2]),int(parts[19]))==(row['pid'],row['state'],row['ppid'],row['pgrp'],row['start_ticks']))
yes('exact29 controls no shared daemon599',admission['required_absent_pids']==sorted(set(oldhistory['required_absent_pids'])|new_controls)and len(admission['required_absent_pids'])==29 and admission['excluded_persistent_shared_daemon']==599 and 599 not in admission['required_absent_pids'])
yes('no fictitious metadata jobs or new live absence',admission['ordinary_jobs_added_for_metadata']is False and admission['fresh_current_absence_observed']is False and admission['proof_acceptance']is False and admission['full_port_complete']is False)
yes('recipe uses new admission history350/29',recipe['history']=={'path':str(B/'admission-history.json'),'sha256':'4a30702f95dda1e7647a9d2942d6c76e0929981df0e1922b33ca0ba94494409a'}and recipe['future_root_admission']['fresh_complete_leader_scan_count']==350 and recipe['future_root_admission']['all_required_control_pids']==admission['required_absent_pids'])
yes('recipe retains all old279 input hashes',all(recipe['exact_input_sha256'].get(p)==h for p,h in oldrecipe['exact_input_sha256'].items()))
yes('recipe complete1045inputs includes1043 worker controls',len(recipe['exact_input_sha256'])==1045 and all(recipe['exact_input_sha256'].get(p)==h for p,h in control.items()))
yes('unchanged resource policy/output set/archive destination',all(recipe[k]==oldrecipe[k]for k in ('policy','expected_output_paths','destination','python','runner','cwd')))
yes('generation2 loader path preserves exact reviewed bytes',recipe['loader']=={'path':str(B/'exact-source-dispatch-guard.py.txt'),'sha256':oldrecipe['loader']['sha256']})
yes('new exclusive job root generation',recipe['job_evidence_root']=='/workspace/.proof-native/persistent-string-promotion-generation4-preservation-jobs-v2')
yes('recipe flags inert and late metadata null',all(recipe[k]is False for k in ('ready','execution_authorization','compiler_launch_authorized','actual_job_started','proof_acceptance','full_port_complete'))and all(recipe[k]is None for k in ('root_source_review','independent_source_review','actual_root_activation','actual_fresh_absence','actual_resources','actual_terminal_collection')))
loader=raw(recipe['loader']['path'],recipe['loader']['sha256']).decode();expected_worker=[recipe['python']['path'],'-I','-B','-c',loader,str(B/'worker.py'),'08c99863cd63ea8039f6e55cb6ae6a8022cbf4ac1996804869d6872de5037d89']
yes('new worker exact-buffer checked dispatch',recipe['worker_command_argv']==expected_worker and loader==template['argv'][4])
expected_runner=[recipe['python']['path'],'-I','-B',recipe['runner']['path'],'--cwd',str(R),'--evidence',recipe['job_evidence_root'],'--timeout','600','--rss-gib','2','--reserve-gib','7','--lock','/workspace/.proof-linux/proof.lock']
for p in sorted(recipe['exact_input_sha256']):expected_runner+=['--input',p]
for p in recipe['expected_output_paths']:expected_runner+=['--output',p]
expected_runner+=['--',*expected_worker];yes('full exact runner argv1045inputs4outputs',recipe['runner_command_argv']==expected_runner)
collection_ref=admission['failed_archive_tool_collection'];collection=doc(collection_ref['path'],collection_ref['sha256']);outer_path=E/'persistent-string-promotion-generation4-preservation-actual-v1/outer-outcome.json';outcome=doc(outer_path,control[str(outer_path)])
postraw=raw(E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py','35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3');pt=ast.parse(postraw);fn=next(n for n in pt.body if isinstance(n,ast.FunctionDef)and n.name=='validate_collection');text=ast.get_source_segment(postraw.decode(),fn)
changes=[('hol_remaining100_completed_audit_actual_tool_terminal_collection_v1',collection['schema']),("result['exit_code'] == 0","result['exit_code'] == 1"),('no successful actual terminal return','no exact failed actual terminal return'),("canon(outcome) + '\\n'","json.dumps(outcome,sort_keys=True,allow_nan=False) + '\\n'")]
for a,b in changes:assert text.count(a)==1;text=text.replace(a,b)
postns={'__name__':'_retained_failed_archive_collection'};exec(compile(postraw,'<pure frozen post>','exec'),postns);exec(compile(text,'<four declared failed-root-terminal adaptations>','exec'),postns)
oldlauncher=E/'persistent-string-promotion-generation4-preservation-root-source-v2/launch.py';review_path=C/'persistent-string-promotion-generation4-preservation-root-source-review-v1.json';rootargv=[recipe['python']['path'],'-I','-B','-c',loader,str(oldlauncher),'c613d7493b69f80e09e46d55c91555fefd87b725590eb90cef1232f679a4b458',str(review_path),control[str(review_path)]]
postns['validate_collection'](collection,rootargv,outcome);yes('full11 exact actualsyncfailed root dispatch/exit1/stdout',collection['session_id']is None and collection['collections']==[]and collection['tool_result']['chunk_id']=='3c7b87')
yes('failed root outcome binds exact supervisedreceipt',outcome['receipt_sha256']=='7913e021c483272f29a7fd9a73386cf668c54eb3c5105319853a95a861ddebd9'and outcome['status']=='preservation_failed'and outcome['outer_exit_code']==1)
result={'schema':'promotion_generation4_preservation_v2_independent_static_metadata_checks_v1','checks':checks,'check_count':len(checks),'all_passed':True,'checked_files':checked,'source_review_scope':'Pure AST/module-constant and finite retained failure-metadata checks; no worker/launcher/filesystem helper or archive fixture invoked.','worker_only_PINS_assignment_changed':True,'canonical_SOURCE_regression_fixed':True,'worker_preserved_proof_history_groups_controls':[349,25],'next_runtime_admission_groups_controls':[350,29],'all1028_failed_receipt_input_declarations_preserved':True,'actual_build_or_canonical_proof_source_payload_read':False,'archive_fixture_or_archive_IO_performed':False,'production_main_process_resource_lock_job_or_compiler_invoked':False,'proof_acceptance':False,'full_port_complete':False}
out=H/'successor-results.json'
with out.open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({k:v for k,v in result.items()if k not in ('checks','checked_files')},sort_keys=True))
