"""Retained-metadata review only; independently reconstruct lengths from frozen schemas."""
import ast,datetime,hashlib,json,shlex,types
from pathlib import Path,PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=Path(__file__).parent
D=E/'persistent-string-promotion-v13-advisory-identity-width-observation-v1'
S=E/'persistent-string-promotion-boundary-selection-v10-draft'
checked={};checks=[]
def need(v,label):
 if not v:raise ValueError(label)
 checks.append(label)
def read(p,h):
 p=Path(p);need(p.is_relative_to(C)and not p.is_symlink(),'finite source metadata '+p.name)
 b=p.read_bytes();need(len(b)<=32*2**20 and hashlib.sha256(b).hexdigest()==h,'exact bounded metadata/source hash '+p.name);checked[str(p)]=h;return b
def doc(p,h):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def compact(v):return (json.dumps(v,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()
def encoded_size(v):return sum(len(x.encode())for x in json.JSONEncoder(sort_keys=True,separators=(',',':'),allow_nan=False).iterencode(v))+1
def defs(tree):return {n.name:n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def assigned(fn,name):return next(n.value for n in fn.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id==name for t in n.targets))
def expr(node):need(isinstance(node,ast.Dict),'frozen dictionary expression only');return compile(ast.Expression(node),'<exact frozen schema expression>','eval')
def save(p,v):
 with p.open('x')as f:json.dump(v,f,indent=2,sort_keys=True);f.write('\n')
prov=doc(D/'provenance.json','4c25d3ab4215c6ff4a4677fdfbeda673ab6133bbdd3f19e9cb0a913a246d3c88')
widths=doc(D/'identity-widths.json','b62dd79d89435e0cc6250b2d7f623c09a9c327ac0c75ffde3dd2b154e04b2312')
actual=doc(D/'serializer-lengths.json','3b031fd6a178fdd0eb0dbf556d898bab2ebd0f2f0db9b7ba506fa9c16419dc8f')
tool=doc(D/'tool-collection.json','79dcb50ddf87f91916880d52d91674479f45d70fdb8c2ca69f541336daf4ddfa')
root_path=C/'persistent-string-promotion-v13-advisory-identity-width-root-source-review-v1.json'
root=doc(root_path,'407d1e6f894082b5ddf6a195e8735d4b6dea01d9ed262487a58b9d75bc9c90f1')
peer_path=E/'persistent-string-promotion-v13-advisory-identity-width-independent-v1/review.json'
peer=doc(peer_path,'5a63e5b655bad4287f5dbc45f468d0173edefbcdfd6d3ea2ee6ea204373ca188')
source_path=E/'persistent-string-promotion-v13-advisory-identity-width-source-v1/observe.py'
read(source_path,'87223ef03f0d5df5d85451586e2d919cd89ef433c52e8761aa1de0be97983758')
need(root['source_review_passed']is peer['source_review_passed']is True and root['blocking_findings']==peer['blocking_findings']==[],'actual source root and independent clearance')
need(root['independent_source_review']==ref(peer_path)and root['source']==peer['source']==prov['source']==ref(source_path),'exact source root/peer/provenance join')
need(root['checked_files'][str(source_path)]==peer['checked_files'][str(source_path)]==checked[str(source_path)],'both source reviews pin selected implementation')
need(peer['reviewer']=='/root/control_adapters'and peer['source_author']=='/root/phase_admission','independent source review authorship disclosed')
need(all(r['proof_acceptance']is r['full_port_complete']is False for r in (root,peer,prov,widths,actual,tool)),'no proof/full-port authority')
for k in ('physical_identity_or_current_absence_accepted','current_payload_hashes_verified','runtime_binding_or_history_issued','complete_later_U_K_R_counted','final_phase_budget_admitted','execution_authorization'):
 need(all(r[k]is False for r in (prov,widths,actual)),'advisory observation false authority '+k)
need(prov['actual_advisory_width_stat_completed']is True and prov['native_payload_contents_opened_or_hashed']is False,'actual source-stat scope')
need(prov['outputs']=={'identity-widths.json':ref(D/'identity-widths.json'),'serializer-lengths.json':ref(D/'serializer-lengths.json')},'exact output metadata join')
need(datetime.datetime.fromisoformat(root['recorded_utc'])<=datetime.datetime.fromisoformat(prov['started_utc'])<=datetime.datetime.fromisoformat(prov['finished_utc']),'root source clearance and advisory observation chronology')
start=tool['start'];polls=tool['polls']
argv=['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','-I','-B',str(source_path),checked[str(source_path)]]
need(start['tool']=='exec_command'and shlex.split(start['arguments']['cmd'])==argv and start['arguments']['workdir']==str(R),'exact reviewed actual advisory source dispatch')
need(start['result']['session_id']==2213 and start['result']['chunk_id']=='417047'and start['result']['output']=='','real yielded start preserved')
need(len(polls)==1 and polls[0]['tool']=='write_stdin'and polls[0]['arguments']['session_id']==2213 and polls[0]['arguments']['chars']=='','one real terminal poll')
terminal=polls[0]['result'];need(terminal['chunk_id']=='4bcc9f'and terminal['exit_code']==0 and 'session_id'not in terminal,'actual clean terminal collected')
terminal_doc=json.loads(terminal['output']);need(terminal_doc['provenance']==ref(D/'provenance.json')and terminal_doc['phase_admitted']is False,'actual terminal binds exact provenance without phase authority')
need(tool['ordinary_proof_or_archive_job']is False,'source advisory operation is not a proof/archive job')
declaration=doc(S/'source-resolution-observation-v1/declaration.json','9bf8e5511c451c00be6143ba69927498a30493ff12f9e69336b184ccae0295dd')
census=doc(S/'source-resolution-observation-v1/stat-census.json','b9183dfb4e33e6e648e257fb4f9961b568f9a8441ec32c57b1abd32eb8d02a63')
role=doc(S/'role-static-contract-v1/contract-v2.json','f337ea7bede08bcaa53c15ec032db92eec0334870c32424a19554b4cac72a83e')
need(prov['declaration']==widths['declaration']==ref(S/'source-resolution-observation-v1/declaration.json')and prov['prior_size_census']==widths['prior_size_census']==ref(S/'source-resolution-observation-v1/stat-census.json'),'widths bind exact original declaration and size census')
pins=declaration['input_refs'];rows=census['rows'];paths=sorted(pins);ancestors=sorted({str(p)for path in paths for p in PurePosixPath(path).parents})
need(rows.keys()==pins.keys()and all(rows[p]['declared_sha256']==pins[p]for p in paths),'complete original advisory map joins')
sizes={p:rows[p]['size']for p in paths};P=sum(sizes.values())
leaf_fields=('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns');parent_fields=('mode','dev','ino','nlink')
need(widths['leaf_identity_fields']==list(leaf_fields)and widths['parent_identity_fields']==list(parent_fields),'exact inherited leaf/ancestor field order')
need(widths['sorted_leaf_paths_sha256']==hashlib.sha256(compact(paths)).hexdigest()and widths['sorted_unique_ancestor_paths_sha256']==hashlib.sha256(compact(ancestors)).hexdigest(),'independently reconstructed path orders')
need(widths['leaf_count']==len(paths)==15714 and widths['unique_ancestor_count']==len(ancestors)==1554,'complete exact width vector domains')
need(len(widths['leaf_identity_decimal_widths'])==len(paths)and len(widths['unique_ancestor_identity_decimal_widths'])==len(ancestors),'exact vector counts')
need(widths['payload_stat_calls']==len(paths)+len(ancestors)==17268 and widths['source_metadata_bootstrap_fstats_not_in_payload_stat_count']is True,'exact advisory payload/ancestor call census, bootstrap separately scoped')
def numbers(vector,fields):
 need(type(vector)is list and len(vector)==len(fields)and all(type(x)is int and x>0 for x in vector),'primitive decimal widths')
 return {k:int('8'*w)for k,w in zip(fields,vector)}
# Independent width-preserving digit choice; differs from observer's power of ten.
leaves={p:numbers(v,leaf_fields)for p,v in zip(paths,widths['leaf_identity_decimal_widths'])}
parents={p:numbers(v,parent_fields)for p,v in zip(ancestors,widths['unique_ancestor_identity_decimal_widths'])}
need(all(len(str(leaves[p]['size']))==len(str(sizes[p]))for p in paths),'every observed size width agrees with separately authenticated census')
need(P==widths['physical_bytes_stat_only']==actual['physical_bytes_stat_only']==terminal_doc['physical_bytes']==1879111469,'unchanged exact advisory physical total')
capture_raw=read(E/'persistent-string-promotion-boundary-preparation-source-v8/prepare.py','ffc406b39946977a52a1b3e370bee871b35c5074d588979a54d1e683b3a73f15')
canonical_raw=read(E/'persistent-string-promotion-final-boundary-review-source-v5/canonical_capture.py','7453207d8d8939fd809dc0347963d9734e153dae2edabb8ecc4769aee51c51c4')
compact_raw=read(E/'persistent-string-promotion-targeted-compact-metadata-source-v1/compact_metadata.py','fbe5fc8b5773b8f89df1565cdc5199b3713ad966f3879eb7805bbda7e77d1962')
capture_defs=defs(ast.parse(capture_raw));canonical_defs=defs(ast.parse(canonical_raw));compact_defs=defs(ast.parse(compact_raw))
namespace={'json':json};exec(compile(ast.Module(body=[compact_defs['compact_metadata_bytes'],capture_defs['envelope']],type_ignores=[]),'<frozen pure encoders>','exec'),namespace)
for fixture in ({'/é\n"':{'x':[0,-1,10**19]}},{},[None,True,False]):
 need(len(namespace['compact_metadata_bytes'](fixture))==len(namespace['envelope'](fixture))==encoded_size(fixture),'exact frozen encoder length and escaping')
inventory_expr=expr(next(n.value for n in capture_defs['inspect_leaf'].body if isinstance(n,ast.Return)))
journal_expr=expr(assigned(capture_defs['read_leaf'],'report'))
methods={n.name:n for n in canonical_defs['Capture'].body if isinstance(n,ast.FunctionDef)}
canonical_expr=expr(assigned(methods['_read'],'row'))
closure_expr=expr(assigned(methods['finish'],'record'))
physical_expr=expr(next(n.value for n in ast.walk(methods['reread_all'])if isinstance(n,ast.Return)and isinstance(n.value,ast.Dict)))
inventory={};first={};second={};journal_bytes=0
for path in paths:
 sha=pins[path];leaf=leaves[path];parentmap={str(p):parents[str(p)]for p in reversed(PurePosixPath(path).parents)}
 inventory[path]=eval(inventory_expr,{'p':PurePosixPath(path),'d':sha,'identity':lambda ignored,leaf=leaf:leaf,'s':None,'parents':parentmap})
 row=eval(journal_expr,{'p':PurePosixPath(path),'expected':sha});row.update(bytes_observed=leaf['size'],observed_sha256=sha,completed=True,identity=leaf,ancestors=parentmap)
 journal_bytes+=len(namespace['envelope'](row))
 for target in (first,second):
  row=eval(canonical_expr,{'path':path,'self':types.SimpleNamespace(pins=pins)})
  row.update(bytes_observed=leaf['size'],observed_sha256=sha,before_identity=leaf,opened_identity=leaf,after_fd_identity=leaf,after_identity=leaf,parents_before=parentmap,parents_after=parentmap,completed=True)
  target[path]=row
closure=eval(closure_expr,{'leaves':leaves,'parents':parents});closure.update(completed=True,leaf_count=len(paths),parent_count=len(ancestors))
physical=eval(physical_expr,{'self':types.SimpleNamespace(pins=pins,total=P,identities=leaves,parents=parents,first_reads=first,second_reads=second),'closure':closure})
actual_lengths={'compact_inventory_bytes':encoded_size(inventory),'each_compact_jsonl_bytes':journal_bytes,'compact_pinmap_bytes':encoded_size(pins),'boundary_capture_shape_for_same_SC_paths_and_observed_widths':encoded_size(physical)}
for k,n in actual_lengths.items():need(actual[k]==n,'independent frozen-schema actual-width arithmetic '+k)
five=actual_lengths['compact_inventory_bytes']+2*journal_bytes+2*actual_lengths['compact_pinmap_bytes'];margin=1947615720-P-five
need(five==actual['five_capture_metadata_bytes_for_observed_widths']==terminal_doc['five_capture_metadata_bytes']==54428540,'exact five distinct successful capture metadata files')
need(margin==actual['provider_margin_after_only_five_capture_metadata_files_for_observed_widths']==terminal_doc['remaining_before_H_and_other_U_K_R']==14075711,'exact remaining necessary provider allowance')
base=Path(role['paths']['capture']['ATTEMPT'])
five_files={str(base/'input-inventory.json'):actual_lengths['compact_inventory_bytes'],str(base/'first-pass.jsonl'):journal_bytes,str(base/'second-pass.jsonl'):journal_bytes,str(base/'declared-input-refs.json'):actual_lengths['compact_pinmap_bytes'],str(base/'checked-input-refs.json'):actual_lengths['compact_pinmap_bytes']}
need(all(p not in pins for p in five_files),'each of the five fresh artifacts is disjoint from SC')
own=Path(__file__);checked[str(own)]=hashlib.sha256(own.read_bytes()).hexdigest()
record={'schema':'promotion_v13_advisory_width_retained_metadata_review_v1','reviewer':'/root/phase_admission','source_author_also_this_reviewer':True,'independent_implementation_reviewer':'/root/control_adapters','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'retained_metadata_and_arithmetic_review_passed':True,'blocking_findings':[],'check_count':len(checks),'checked_source_and_metadata':dict(sorted(checked.items())),'advisory_observation':ref(D/'provenance.json'),'actual_tool_collection':ref(D/'tool-collection.json'),'root_source_review':ref(root_path),'independent_source_review':ref(peer_path),'review_method':'Exact retained metadata hashes/tool terminal joins, then separate dictionary-expression reconstruction from frozen original consumer schemas and distinct width-equivalent numerals. No observed source main, consumer method, provider, payload open or repeat lstat invoked.','selected_path_count':15714,'unique_ancestor_count':1554,'advisory_physical_bytes':P,'exact_success_metadata_lengths_for_observed_widths':actual_lengths,'five_distinct_capture_artifact_paths_and_sizes':five_files,'five_file_sum':five,'necessary_provider_allowance_after_only_these_five_files_before_other_additions':margin,
 'five_file_interpretation':'One inventory, two separately stored full JSONL journals, two separately stored compact declared/checked maps. Identical contents at different paths count twice. Their two maps are not the nested input_refs inside the separately serialized binding or preparation result.',
 'not_in_five_file_sum':['complete root binding including its own nested input_refs','generated history H','preparation-result including complete_input_refs and historical summary','source arguments,metadata-capture,outcome,request and actual acceptance records','tool wrappers/collections and required source/root/peer controls','U additions,capsule K and final boundary report R','external live raw bootstrap/encoding copies,parsed objects,RSS and failure persistence'],
 'boundary_shape_scope':'81,298,956 bytes is the boundary capture successful-record shape for these SC paths/widths only. It is not a final SB forecast, not itself one of the five initial capture artifacts, and not implicitly a physical SW input; future reader/authority closure governs every actual control.',
 'no_implicit_source_provenance_in_U':True,'future_capture_identity_widths_guaranteed':False,'actual_payload_contents_read_or_stat_repeated':False,'current_identity_or_absence_accepted':False,'complete_later_U_K_R_counted':False,'final_phase_budget_admitted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(O/'review.json',record)
print(json.dumps({'review':str(O/'review.json'),'sha256':hashlib.sha256((O/'review.json').read_bytes()).hexdigest(),'checks':len(checks),'five_file_bytes':five,'remaining_before_H_and_other_U_K_R':margin,'exact_lengths':actual_lengths,'no_repeat_stat_or_payload_read':True,'final_phase_admitted':False,'full_port_complete':False},sort_keys=True))
