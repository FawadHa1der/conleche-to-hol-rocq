from pathlib import Path
import json,hashlib,re,argparse
ap=argparse.ArgumentParser();ap.add_argument('--output');args=ap.parse_args()
R=Path(__file__).resolve().parents[3];P=R/'port';L=P/'verification/logs';H=P/'hol-light'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
pins={'port/verification/logs/hol-native-semantic-dependency-catalog-v1.json': '735049475f9aef24f9400f43f2d76754db678c2a698d06a4d3a6c472d1e9a36e', 'port/verification/logs/hol-native-semantic-closure-v2.json': '5ddc4c2816efd2f048fa6819b6d4073e1b5595c49549d4cc7aec8ac78be045f9', 'port/verification/logs/hol-native-checked-parts56-warm-attempt2-checkpoint.json': '052d77acd182d932559abcbf8f24467dea85f1f1887ae43c397d423f9fb3f197', 'port/verification/logs/hol-native-checked-parts56-warm-proposal-v1.json': '5aa49ae14ee62f73f61bfb6f902d8e968208506f096e2391ec7ef21b6120dec2', 'port/verification/logs/hol-forward-table-invariant-source-review-v1.json': '82b44627177508ba80870a10fbec8058ad2f8428194fa099c7c9286959f39543', 'port/verification/logs/hol-native-checked-parts4-selection-v1.json': '08c58752dadb868e3de4f8f4478ad638268d713245ae448a275934f785c3d095', 'port/verification/logs/hol-native-post-checked-parts-later-receipts-v1.json': '2c7966f5f15089a788acfe2a3948a1aa4f2a855041092063118221f825fe2a5a', 'port/verification/logs/hol-forward-available-entry-context-review-v1.json': '90400bdada0e991674fdd44792a1856d895eaf58714da624eab4a55c180fe661', 'port/verification/logs/hol-forward-full-runtime-source-review-v1.json': 'd42381def79948255b366d39b109240cee9309ae7272fbafaabe76e7261d4e0d'}
for f,h in pins.items():assert sha(R/f)==h,(f,'changed planning input')
cat=json.loads((L/'hol-native-semantic-dependency-catalog-v1.json').read_text())['catalog'];cl=json.loads((L/'hol-native-semantic-closure-v2.json').read_text());c=json.loads((L/'hol-native-checked-parts56-warm-attempt2-checkpoint.json').read_text());w=json.loads((L/'hol-native-checked-parts56-warm-proposal-v1.json').read_text());baseline=set(c['new_baseline_units']);uninit=set(w['new_parent_uninitialized_globals_for_future_admission']);base=baseline-uninit
three=['Source_large_prop_runs','Source_field_recovery_checks','Source_sum_ctor_field_checks'];final='Source_projection_checked_parts';after=base|set(three)|{final}
def deps(n):
 d=cl['descriptors'].get(n)
 if d is None:return None
 return sorted(set(d['required_initializers']+d['relocation_get_compunits']+cl['source_open_dependencies'].get(n,[]))-{n})
def closure(root,available):
 done=set(available);active=[];order=[];issues=[]
 def go(n):
  if n in done:return
  if n in active:issues.append({'cycle':active+[n]});return
  if n not in cat or deps(n)is None:issues.append({'no_exact_compiled_descriptor':n});return
  active.append(n)
  for x in deps(n):go(x)
  active.pop();done.add(n);order.append(n)
 go(root)
 return {'root':root,'order':order,'count':len(order),'issues':issues,'missing_historical_cmi_hashes':[n for n in order if not cat[n].get('interface_sha256')], 'source_only_current_hash_mismatches':[n for n in order if (q:=H/(n[0].lower()+n[1:]+'.ml')).exists()and sha(q)!=cat[n].get('source_sha256')]}
roots=['Source_projection_checked_parts','Source_projection_native_static','Source_projection_native_witness','Source_projection_checked_body','Source_container_history_services']
res={n:closure(n,base|set(three) if n==final else after)for n in roots}
# Record a concrete sequence, reducing earlier restored closures from later ones.
avail=set(after);sequential=[]
for n in roots[1:]:
 d=closure(n,avail);sequential.append(d);avail.update(d['order'])
# Source-only dependency closure for the preserved replacements. Each exact
# catalog provider remains a separately admitted sealed-source boundary.
extra={}
for x in json.loads((L/'hol-forward-table-invariant-source-review-v1.json').read_text())['fresh_compile_provider_requirements']:
 extra.setdefault(x['unit'],set()).add(x['explicit_compile_open'])
texts={};new=[];boundaries=set();active=[];issues=[]
def source_go(n):
 if n in base or n in new:return
 if n in cat:boundaries.add(n);return
 if n in active:issues.append({'source_cycle':active+[n]});return
 q=H/(n[0].lower()+n[1:]+'.ml')
 if not q.exists():issues.append({'missing_source_provider':n});return
 s=q.read_text();texts[n]={'path':str(q.relative_to(R)),'sha256':sha(q),'source_opens':re.findall(r'^open\s+(\w+)\s*;;',s,re.M),'additional_compile_opens':sorted(extra.get(n,[])),'source_only_not_compiled_required_globals':True}
 active.append(n)
 for x in sorted(set(texts[n]['source_opens'])|extra.get(n,set())):source_go(x)
 active.pop();new.append(n)
newroots=['Source_projection_available_entry_checked','Source_projection_available_table_types_checked_inputs','Source_container_history_actual_graph_kit_from_inputs_exact','Source_container_history_prefix_witness_runtime_joined','Source_container_history_initial_runtime_joined']
for n in newroots:source_go(n)
roottraces={}
for root in newroots:
 seen=set();todo=[root]
 while todo:
  n=todo.pop()
  if n in seen:continue
  seen.add(n)
  if n in texts:todo.extend(texts[n]['source_opens']+texts[n]['additional_compile_opens'])
 roottraces[root]={'new_source_units':[n for n in new if n in seen],'catalog_provider_boundaries':sorted(seen&boundaries)}
result={'baseline_receipt_sha256':sha(L/'hol-native-checked-parts56-warm-attempt2-checkpoint.json'),'baseline_parent':c['new_parent_identity'],'baseline_units':len(baseline),'uninitialized_globals_excluded':sorted(uninit),'fresh3_hypothetical_only':three,'per_provider':res,'incremental_sealed_provider_sequence':sequential,'source_only_replacement_order':new,'source_records':texts,'catalog_boundaries':sorted(boundaries),'source_issues':issues,'root_traces':roottraces}


found=json.loads((L/'hol-native-post-checked-parts-later-receipts-v1.json').read_text())['records']
assert len(found)==11 and len(new)==57 and len(boundaries)==181 and not issues
for unit,rows in found.items():
 assert unit in texts and len(rows)==1
 row=rows[0];receipt=R/row['receipt'];assert sha(receipt)==row['sha256'];r=json.loads(receipt.read_text());assert r['exit_code']==0 and r['module_exports'][unit]==row['exports']
 stem=unit[0].lower()+unit[1:];assert r['source_sha256']['hol-light/'+stem+'.ml']==row['source_sha256']==texts[unit]['sha256']
 assert r['object_sha256'][unit+'.cmo']==row['object_sha256']and r['interface_sha256'][unit+'.cmi']==row['interface_sha256']
 log=P/'verification'/row['original_log'];assert sha(log)==row['original_log_sha256']
 for export in row['exports']:assert export in log.read_text()
 for file in [receipt,log,H/(stem+'.ml')]:pins[str(file.relative_to(R))]=sha(file)
for unit,row in texts.items():
 assert sha(R/row['path'])==row['sha256'];pins[row['path']]=row['sha256']
 row['evidence_status']='later_success_receipt_with_matching_current_source_not_native_admitted'if unit in found else 'preserved_source_no_matching_success_receipt_in_bounded_checkpoint_search'
 row['compiled_required_global_evidence_not_available_in_catalog']=True
 row['later_successful_receipts']=found.get(unit,[])
selection=json.loads((L/'hol-native-checked-parts4-selection-v1.json').read_text())
result.pop('fresh3_hypothetical_only');result['fresh3_compiled_but_theorem_initializers_not_executed']=three
result.update(status='post_checked_parts_dependency_frontier_source_metadata_only',reviewer_sha256=sha(__file__),input_pins=pins,actual_accepted_native_baseline=282,prospective_first_cohort=dict(proof_units=selection['topological_order'],exports=9,controls=3,total_objects=7,resulting_baseline_units=289,source_implementation_build_verified=True,proof_execution_observed=False,selection_sha256=sha(L/'hol-native-checked-parts4-selection-v1.json')),catalog_missing_interface_hash_limit='Counts mean absent historical-byte fields in the frozen catalog, not proven absence of every historical receipt. Resolve exact evidence or separately compile unchanged sources against reviewed ABI; never invent historical byte identity.',closure_limit='Counts conservatively include both actual original required/get-global edges and explicit original source-open initialization edges. They are prospective after the four-unit batch succeeds. No listed closure is admitted as a single warm cohort; timing, artifact snapshots, original receipts, current CRCs and partition guards remain to be reviewed.',later_receipt_evidence=dict(nodes_outside_catalog=57,matching_later_source_success_receipts=11,unclassified_source_nodes=46,correction='The57-node count is not an uncompiled-unit count. Eleven already have matching successful original receipt source maps; their actual object admission remains pending.'),first_fresh_available_entry_source_cohort=['Source_context_exact','Source_projection_available_checked_witness','Source_projection_available_entry_checked'],first_fresh_cohort_required_sealed_providers=['Source_container_history_services','Source_projection_checked_body','Source_projection_native_witness','Source_projection_native_static','Source_projection_checked_parts','Source_table_type_laws'],source_context_audit_sha256=sha(L/'hol-forward-available-entry-context-review-v1.json'),semantic_frontier=[dict(stage='available entry',remaining='Native provider restoration and execution of the preserved witness/entry proof bodies. Source audit matches all actual SPECL arguments and input premises; kernel type/tactic/final hyp/frees checks remain unobserved.',added_callback=False),dict(stage='available table',remaining='Execute exact accepted-row metadata and entry-typing composition, then joint table-fold invariant carrying native records, names, transfer, typing and field equations. Do not assume output table typing or full history of the temporary former environment.',added_callback=False),dict(stage='fifth graph law and complete kit',remaining='Execute prior-record and accepted-pass static-input extraction, concrete fifth-law application, and same-seven-witness composition with first-four-laws provider. Conditional goodFields/fitted prefix is the original final-model typing obligation, not a new callback.',added_callback=False),dict(stage='installed state and full fold',remaining='Execute generated recursor installed state, checking-to-target transfer, table-installed history and induction over actual full declaration acceptance. Preserve quotient availability alternatives and native definition/runtime-certificate facts already exposed by frozen runtime packet.',added_callback=False),dict(stage='production cached checker',remaining='Fixed-core full-fold statement is about source_checkFullFold(source_core mode). Original cached production InstallRun refinement and arbitrary-fuel/cache work remain Parser-owned, uncompiled separate work.',added_callback=False)],no_compiler_proof_fifo_or_parent_action=True)
text=json.dumps(result,indent=2)+'\n'
if args.output:
 out=Path(args.output);assert not out.exists();out.write_text(text)
print(text,end='')
