"""Final MAT7 two-literal source review. No materializer or finalizer execution."""
import ast,copy,datetime,hashlib,json,pathlib,shlex,stat
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-boundary-builder-source-v7';O=E/'persistent-string-promotion-boundary-builder-independent-source-v7';V=E/'persistent-string-promotion-recovery-gate-source-v12'
checked={};checks=[]
def ck(x,s):
 if not x:raise AssertionError(s)
 checks.append(s)
def read(p,h=None):
 p=pathlib.Path(p);a=p.lstat();ck(p.is_relative_to(C)and stat.S_ISREG(a.st_mode)and a.st_size<=16*2**20,'finite source/metadata:'+str(p));b=p.read_bytes();z=p.lstat();ck((a.st_dev,a.st_ino,a.st_size,a.st_mtime_ns,a.st_ctime_ns)==(z.st_dev,z.st_ino,z.st_size,z.st_mtime_ns,z.st_ctime_ns),'stable:'+str(p));digest=hashlib.sha256(b).hexdigest()
 if h:ck(digest==h,'SHA:'+str(p))
 checked[str(p)]=digest;return b
def js(p,h=None):return json.loads(read(p,h))
def descriptor(v):return js(v['path'],v['sha256'])
def node(t):return next(n for n in t.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='SOURCES')
draft=read(H/'materialize_boundary.draft.py','86f3205b69b20acaf9192bd951cdb3feacf04a1242c12dd1602597176daa04f7').decode();final=read(H/'materialize_boundary.py','428479310665bb196248277517a1f689094603b645132fd2056188c3db226f2d').decode()
old=ast.parse(draft);new=ast.parse(final);a=node(old);b=node(new);before=ast.literal_eval(a.value);after=ast.literal_eval(b.value)
root_sha='275c1fe996106d273148aab408657874820355b7af953af25e5982dd7cabf6b6';peer_sha='ff016ad88ab986accb09ba7dd21b7ee880de882b3ff6eba0739c16cbb0a16398'
ck([k for k,v in before.items()if v[1]is None]==['source_root','source_peer'],'draft exactly two unresolved review pins')
ck({k for k in before if before[k]!=after[k]}=={'source_root','source_peer'}and set(before)==set(after),'only two source descriptors changed')
ck(after['source_root']==(before['source_root'][0],root_sha)and after['source_peer']==(before['source_peer'][0],peer_sha),'two exact concrete review SHA replacements and unchanged paths')
ck(all(type(h)is str and len(h)==64 for p,h in after.values()),'final source no unresolved digest')
expected=dict(before);expected['source_root']=after['source_root'];expected['source_peer']=after['source_peer']
ck(draft.replace(ast.get_source_segment(draft,a),'SOURCES = '+repr(expected),1)==final,'exact finalizer source selector reproduces final bytes')
ck(draft.split(ast.get_source_segment(draft,a),1)==final.split(ast.get_source_segment(final,b),1),'all bytes outside SOURCES assignment identical')
old.body.remove(a);new.body.remove(b);ck(ast.dump(old,include_attributes=False)==ast.dump(new,include_attributes=False),'all remaining module AST identical')
olddefs={n.name:ast.get_source_segment(draft,n)for n in old.body if isinstance(n,(ast.ClassDef,ast.FunctionDef))};newdefs={n.name:ast.get_source_segment(final,n)for n in new.body if isinstance(n,(ast.ClassDef,ast.FunctionDef))};ck(olddefs==newdefs and len(newdefs)==31,'all31 function/class source bytes identical')
ck(hashlib.sha256(newdefs['Memory'].encode()).hexdigest()=='9bf7de85fcb53d4952925890f73727d4d476e20471be0722a6a293b2ad467192','final Memory matches independently reviewed16384 count/history class')
root=js(after['source_root'][0],root_sha);peer=js(after['source_peer'][0],peer_sha)
ck(root['schema']=='persistent_string_promotion_recovery_root_source_review_v12'and root['issuer']=='root','exact root V12 source review')
ck(peer['schema']=='persistent_string_promotion_recovery_independent_source_review_v12'and peer['reviewer']=='gen5_actual_peer_resume','exact independent V12 source review')
ck(root['independent_source_review']=={'path':after['source_peer'][0],'sha256':peer_sha},'root binds exact peer')
for record in (root,peer):
 ck(record['source_review_passed']is True and record['blocking_findings']==[],'completed source review')
 for k in ('execution_authorization','proof_acceptance','full_port_complete'):ck(record[k]is False,'source-only review flag:'+k)
 ck(record['checked_files'].get(str(H/'materialize_boundary.draft.py'))==checked[str(H/'materialize_boundary.draft.py')],'review binds exact draft')
 for k in ('plan','guard','outer','helper','source_migration'):
  p,h=after[k];ck(record['checked_files'].get(p)==h,'review binds selected final interface:'+k)
for key in ('plan','guard','outer','helper','source_migration'):
 p,h=after[key];read(p,h)
sourcefinal=js(H/'source-finalization.json','c97ba6d31e5f43b7336f6e9aa5bdf99d738c80305d8d74c639b1e35c61aed3d2');dispatch=js(H/'finalization-tool-return.json','a65f71a779b883dff53c4c3ae4a1ba6bbaefb3d8b4974215057d72fe1281a04a')
read(H/'finalize-source.py','4615d5ff8877628c2206c2348156c6d5165b0bba9cf052f7a780e3d11864adfa')
ck(set(dispatch)=={'arguments','result'}and set(dispatch['arguments'])=={'cmd','workdir','max_output_tokens'},'exact retained author invocation wrapper fields')
ck(shlex.split(dispatch['arguments']['cmd'])==['PYTHONDONTWRITEBYTECODE=1','python3','verification/cloud/evidence/persistent-string-promotion-boundary-builder-source-v7/finalize-source.py',root_sha,peer_sha]and dispatch['arguments']['workdir']==str(R),'exact source finalizer invocation and two review arguments')
result=dispatch['result'];ck(result['chunk_id']=='0a0e61'and type(result['exit_code'])is int and result['exit_code']==0 and 'session_id'not in result,'synchronous terminal0a0e61 exit0')
out=json.loads(result['output']);ck(set(out)=={'finalized_source','actual_prepare_performed','full_port_complete'}and out['finalized_source']==sourcefinal['source']and out['actual_prepare_performed']is False and out['full_port_complete']is False,'terminal exact source-only result')
for k,p in [('draft',H/'materialize_boundary.draft.py'),('source',H/'materialize_boundary.py')]:ck(sourcefinal[k]=={'path':str(p),'sha256':checked[str(p)]},'finalization record source join:'+k)
ck(sourcefinal['source_root_review']=={'path':after['source_root'][0],'sha256':root_sha}and sourcefinal['source_peer_review']=={'path':after['source_peer'][0],'sha256':peer_sha},'finalization record reviews join')
ck(sourcefinal['schema']=='promotion_boundary_materializer_v7_two_review_pin_finalization_v1'and sourcefinal['issuer']=='root'and sourcefinal['only_source_root_and_source_peer_sha_literals_changed']is True and sourcefinal['all_function_bytes_unchanged']is True,'exact finalization assertions independently reproduced')
for k in ('actual_gate_issued','actual_prepare_performed','compiler_launch_authorized','execution_authorization','full_port_complete','proof_acceptance'):ck(sourcefinal[k]is False,'finalization scope:'+k)
utc=lambda x:datetime.datetime.fromisoformat(x);ck(utc(peer['recorded_utc'])<=utc(root['recorded_utc'])<=utc(sourcefinal['recorded_utc']),'recorded review/finalization chronology')
freeze=js(V/'freeze.json','ba41a8fd98c0cf8eb15620cca8f8be31e778c6d90034a31578b37396821bc45b');descriptor(freeze['manifest']);ck(freeze['materializer_draft']==sourcefinal['draft'],'immutable original draft freeze retained')
prior=descriptor(peer['component_results']);interfaces=descriptor(peer['route_interface_results']);ck(prior['passed']is True and prior['concrete_mat_draft_memory_slice_verified']is True and interfaces['passed']is True and interfaces['inert_prepare_early_refusal_only']is True,'prior concrete source/interface checks bound, not rerun')
ck(peer['materializer_finalized_source_reviewed']is False,'historical combined source review not retroactively upgraded')
report={'schema':'promotion_boundary_materializer_v7_independent_final_source_checks_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'passed':True,'checks':checks,'checks_count':len(checks),'checked_files':checked,'identical_function_class_definitions':31,'only_changed_source_refs':['source_root','source_peer'],'exact_source_selector_reproduced_byte_identically':True,'all_bytes_outside_sources_assignment_unchanged':True,'all_other_module_ast_unchanged':True,'final_memory_class_sha256':'9bf7de85fcb53d4952925890f73727d4d476e20471be0722a6a293b2ad467192','source_review_maps_followed':False,'runtime_metadata_maps_followed':False,'finalizer_or_prepare_executed_by_reviewer':False,'actual_inputs_opened':False,'actual_gate_created':False,'proof_acceptance':False,'full_port_complete':False}
with(O/'results.json').open('x')as f:json.dump(report,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'passed':True,'checks':len(checks),'checked_files':len(checked),'results_sha256':hashlib.sha256((O/'results.json').read_bytes()).hexdigest()}))
