"""Narrow independent final MAT8 source and exact finalization receipt check.

Parse sources and finite JSON only. Do not import or invoke MAT/finalizer/provider.
"""
import ast,datetime,hashlib,json,shlex,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-boundary-builder-source-v8';V=E/'persistent-string-promotion-recovery-gate-source-v13';O=Path(__file__).parent
pins={};checks=[]
def raw(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.suffix in ('.py','.json','.md','.txt');a=p.lstat();assert p.resolve(strict=True)==p and stat.S_ISREG(a.st_mode)and a.st_nlink==1 and a.st_size<=16*2**20
 b=p.read_bytes();z=p.lstat();assert all(getattr(a,k)==getattr(z,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'));s=hashlib.sha256(b).hexdigest();assert h is None or s==h,(str(p),s,h);assert str(p)not in pins or pins[str(p)]==s;pins[str(p)]=s;return b
def doc(p,h=None):return json.loads(raw(p,h))
def ref(p):return {'path':str(p),'sha256':pins[str(p)]}
def check(label,value):assert value,label;checks.append(label)
def nodes(source):
 t=ast.parse(source);ns=[n for n in t.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='SOURCES'];assert len(ns)==1;return t,ns[0]
def defs(source):
 ns=[n for n in ast.parse(source).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))];assert len(ns)==len({n.name for n in ns});return {n.name:ast.get_source_segment(source,n)for n in ns}
draft=raw(H/'materialize_boundary.draft02.py','d669d66b941f382a4a1c915b7e4c42ea4bbbabec5d51121fa3b25e31db514eae').decode()
final=raw(H/'materialize_boundary.py','5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71').decode()
finalizer=raw(H/'finalize-source.py','b1f2a3ca5e0cac7dedef0e9f03599724926a019ecb82149fba8f9a9264801093')
rt=C/'persistent-string-promotion-recovery-root-source-review-v13.json';pt=C/'persistent-string-promotion-recovery-independent-source-review-v13.json'
root=doc(rt,'19a88b4ded215981b4eee45bab3c9187152f3fd0599ea607ccb02b261fd0552c');peer=doc(pt,'6ab1a790d8219fcca4ccd64e9f76ee81f61186f8b50266230a8ba7753fe35968')
bt,bn=nodes(draft);ft,fn=nodes(final);bs=ast.literal_eval(bn.value);fs=ast.literal_eval(fn.value)
check('same exact source selector keys',set(bs)==set(fs))
check('only two previously null review hashes changed',{k for k in bs if bs[k]!=fs[k]}=={'source_root','source_peer'}and [k for k in bs if bs[k][1]is None]==['source_root','source_peer'])
check('no source selector paths changed',all(bs[k][0]==fs[k][0]for k in bs))
check('exact finalized root pin',fs['source_root']==(str(rt),pins[str(rt)]))
check('exact finalized independent pin',fs['source_peer']==(str(pt),pins[str(pt)]))
check('all final source selectors concrete',all(type(h)is str and len(h)==64 for p,h in fs.values()))
expected=dict(bs);expected['source_root']=fs['source_root'];expected['source_peer']=fs['source_peer'];oldtext=ast.get_source_segment(draft,bn);newtext='SOURCES = '+repr(expected)
check('unique source replacement site',draft.count(oldtext)==1)
check('exact finalizer string selector operation reproduces all final bytes',draft.replace(oldtext,newtext,1)==final)
check('all bytes outside SOURCES unchanged',draft.split(oldtext)==final.split(ast.get_source_segment(final,fn)))
bt.body.remove(bn);ft.body.remove(fn);check('all remaining module AST unchanged',ast.dump(bt)==ast.dump(ft))
before,after=defs(draft),defs(final);check('all33 functions and classes byte identical',len(before)==len(after)==33 and before==after)
for name in ('Memory','RetainedSnapshot','seal_prepared_context','reuse_prepared_context','prepare','materialize','source_closure'):
 check('critical interface byte conserved '+name,before[name]==after[name])
check('exact root review closed envelope',set(root)==set('schema issuer recorded_utc source_review_passed blocking_findings checked_files independent_source_review execution_authorization proof_acceptance full_port_complete'.split()))
check('exact current root peer review schemas',root['schema']=='persistent_string_promotion_recovery_root_source_review_v13'and peer['schema']=='persistent_string_promotion_recovery_independent_source_review_v13'and root['issuer']=='root'and peer['reviewer']!='root')
check('root explicitly binds same peer',root['independent_source_review']==ref(pt))
for label,value in [('root',root),('peer',peer)]:
 check(label+' source passed without blockers',value['source_review_passed']is True and value['blocking_findings']==[])
 check(label+' cannot authorize runtime or accept proofs',all(value[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete')))
 check(label+' binds reviewed draft',value['checked_files'].get(str(H/'materialize_boundary.draft02.py'))==pins[str(H/'materialize_boundary.draft02.py')])
 check(label+' binds held finalizer',value['checked_files'].get(str(H/'finalize-source.py'))==pins[str(H/'finalize-source.py')])
 for k in ('plan','guard','outer','helper','source_migration','prepared_context','prepared_context_root','prepared_context_peer'):
  p,h=fs[k];raw(p,h);check(label+' exact selected source join '+k,value['checked_files'].get(p)==h)
context=doc(H/'materializer-context.json','1404cf297bc9683466d6273282475c39a5ba98f04adb1b852cdcfe3244fd5ca7')
for key,source_key in [('prepared_context_source','prepared_context'),('prepared_context_root','prepared_context_root'),('prepared_context_peer','prepared_context_peer')]:
 check('prepared context descriptor join '+key,context[key]=={'path':fs[source_key][0],'sha256':fs[source_key][1]})
fragment=raw(*fs['prepared_context']).decode();check('both embedded prepared context functions remain exact',all(after[n]==v for n,v in defs(fragment).items())and set(defs(fragment))=={'seal_prepared_context','reuse_prepared_context'})
pcroot=doc(*fs['prepared_context_root']);pcpeer=doc(*fs['prepared_context_peer']);check('prepared context root peer source joins remain complete',pcroot['source']==context['prepared_context_source']==pcpeer['source']and pcroot['independent_source_review']==context['prepared_context_peer']and pcroot['fragment_contract_review_passed']is True and pcpeer['fragment_contract_review_passed']is True)
manifest=doc(V/'manifest.json','8e046df926f9bad2cb0a47daee06392824625ac37a510417c16d1f14d591f289');freeze=doc(V/'freeze.json','ace9eabe095b8e88112b8b04ed9bfea1033552f2338b3ea7cfc738f3ae53f5d6')
check('prior combined freeze binds reviewed inert draft and held finalizer',freeze['manifest']==ref(V/'manifest.json')and freeze['materializer_draft']==ref(H/'materialize_boundary.draft02.py')and manifest['files'].get(str(H/'finalize-source.py'))==pins[str(H/'finalize-source.py')])
check('prior combined review remains historical and does not claim finalized source',peer['materializer_finalized_source_reviewed']is False and peer['materializer_draft']==ref(H/'materialize_boundary.draft02.py')and peer['materializer_finalizer']==ref(H/'finalize-source.py'))
prior=doc(V/'combined-source-independent-v1/materializer-source-checks.json','1f93de06b8b98c149446d36e4d32a4c830efa58fa705e3acb13bc97ceefe6178');packet=doc(V/'combined-source-independent-v1/frozen-packet-checks.json','f6396e409f48fcc27f22da89cba0475c385efb0d1c1ea977578827b992effaad')
check('prior41 source and fictional caller checks bound not rerun',prior['checks_passed']==41 and prior['source_reconstruction_passed']is True and prior['fictional_context_and_caller_checks_passed']is True and prior['source']==ref(H/'materialize_boundary.draft02.py')and peer['component_reviews']['materializer_source_checks']==ref(V/'combined-source-independent-v1/materializer-source-checks.json'))
check('prior held finalizer independent clearance bound',packet['finalizer_source_review_passed']is True and packet['finalizer_executed']is False and peer['frozen_packet_checks']==ref(V/'combined-source-independent-v1/frozen-packet-checks.json'))
meta=doc(H/'source-finalization.json');check('exact closed finalization record fields',set(meta)==set('schema issuer recorded_utc draft source source_root_review source_peer_review only_source_root_and_source_peer_sha_literals_changed all_function_bytes_unchanged actual_prepare_performed actual_gate_issued execution_authorization compiler_launch_authorized proof_acceptance full_port_complete'.split()))
check('exact current finalization record schema and descriptors',meta['schema']=='promotion_boundary_materializer_v8_two_review_pin_finalization_v1'and meta['issuer']=='root'and meta['draft']==ref(H/'materialize_boundary.draft02.py')and meta['source']==ref(H/'materialize_boundary.py')and meta['source_root_review']==ref(rt)and meta['source_peer_review']==ref(pt))
check('finalization record makes only conserved source claims',meta['only_source_root_and_source_peer_sha_literals_changed']is True and meta['all_function_bytes_unchanged']is True and all(meta[k]is False for k in ('actual_prepare_performed','actual_gate_issued','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete')))
wrapper=doc(H/'finalization-tool-return.json');check('exact root observed finalization wrapper',wrapper['schema']=='root_observed_source_finalization_tool_return_v1'and set(wrapper)=={'schema','arguments','result','full_port_complete'}and wrapper['full_port_complete']is False)
argv=shlex.split(wrapper['arguments']['cmd']);check('exact two-hash isolated finalizer command',argv==['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','-I','-B',str(H/'finalize-source.py'),pins[str(rt)],pins[str(pt)]])
terminal=wrapper['result'];check('actual55bb3b exitzero no remaining session',terminal['chunk_id']=='55bb3b'and terminal['exit_code']==0 and 'session_id'not in terminal)
stdout=json.loads(terminal['output']);check('exact finalization terminal output source and false runtime flags',stdout=={'finalized_source':ref(H/'materialize_boundary.py'),'actual_prepare_performed':False,'full_port_complete':False})
def utc(v):return datetime.datetime.fromisoformat(v.replace('Z','+00:00'))
check('finalization follows peer then root source clearance',utc(peer['recorded_utc'])<=utc(root['recorded_utc'])<=utc(meta['recorded_utc']))
plan=doc(*fs['plan']);check('all18 actual anchors stay null',len(plan['actual_anchors'])==18 and all(v is None for v in plan['actual_anchors'].values()))
check('all declared source joins present in root review metadata only',all(root['checked_files'].get(p)==h for p,h in plan['source_inputs'].items()))
raw(Path(__file__))
result={'schema':'promotion_mat8_finalized_source_independent_narrow_results_v1','checks_passed':len(checks),'checks':checks,'checked_files':pins,'source':ref(H/'materialize_boundary.py'),'frozen_draft':ref(H/'materialize_boundary.draft02.py'),'source_finalization':ref(H/'source-finalization.json'),'finalizer':ref(H/'finalize-source.py'),'source_root':ref(rt),'source_peer':ref(pt),'candidate':ref(Path(fs['plan'][0])),'author_manifest':ref(V/'manifest.json'),'author_freeze':ref(V/'freeze.json'),'finalization_command':ref(H/'finalization-tool-return.json'),'prepared_context':{k:context[k]for k in ('prepared_context_source','prepared_context_root','prepared_context_peer')},'verification':{'only_changed_source_refs':['source_root','source_peer'],'all_bytes_outside_sources_assignment_unchanged':True,'all_other_module_ast_unchanged':True,'identical_function_class_definitions':len(before),'exact_source_selector_reproduced_byte_identically':True,'frozen_draft_unchanged':True,'final_memory_class_sha256':hashlib.sha256(after['Memory'].encode()).hexdigest(),'prepared_context_joins_complete':True,'prior_concrete_materializer_interface_checks_bound_not_rerun':True,'finalizer_terminal_chunk':'55bb3b','finalizer_terminal_exit_code':0,'selected_source_metadata_files_rehashed':len(pins),'independent_narrow_checks_passed':len(checks)},'root_checked_map_entries_not_followed':len(root['checked_files']),'peer_checked_map_entries_not_followed':len(peer['checked_files']),'runtime_metadata_maps_followed':False,'actual_prepare_or_materialize_called':False,'actual_inputs_opened':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
out=O/'results.json'
with out.open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'results':str(out),'sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'checks_passed':len(checks),'checked_files':len(pins),'functions_and_classes_unchanged':len(before),'actual_prepare_or_materialize_called':False,'full_port_complete':False}))
