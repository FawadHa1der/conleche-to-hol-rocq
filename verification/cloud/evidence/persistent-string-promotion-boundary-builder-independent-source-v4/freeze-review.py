"""Seal source-only independent V4 review; finite source/control pins only."""
from pathlib import Path
import ast,datetime,hashlib,json
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-boundary-builder-source-v4';P=E/'persistent-string-promotion-boundary-builder-independent-source-v4';Q=E/'persistent-string-promotion-boundary-builder-v4-closure-peer-v1'
REPORT=C/'persistent-string-promotion-boundary-builder-independent-source-review-v4.json'
def sha(raw):return hashlib.sha256(raw).hexdigest()
def raw(path):return Path(path).read_bytes()
def doc(path):return json.loads(raw(path))
def ref(path):return {'path':str(path),'sha256':sha(raw(path))}
def save(path,value):
 b=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 with Path(path).open('xb')as f:f.write(b)
 return {'path':str(path),'sha256':sha(b)}
fixed={str(H/'materialize_boundary.py'):'b8613cf43381e69ba0f5823055a0fdcdca0e9d2831ac9e7a1fd205c6c032bcd5',str(H/'manifest.json'):'f1ef79bfc85a227de87693186ce979e1f4555f366e896c0ae253928fdff96e64',str(H/'freeze.json'):'b0085461b2da57ca26e10e76a1d30d7da7af2577f93baa075476a63aa4a50376',str(C/'persistent-string-promotion-boundary-builder-source-candidate-v4.json'):'50fb5b8e69c040cad61ae6c01cec5592eb2338e242816865c0c5159718d8799f',str(E/'persistent-string-promotion-boundary-builder-source-freeze-collection-v4.json'):'a26379cd4b51318ee9d4ca4265f96e4345320d269344598e24f7c11e98c95760',str(Q/'review.json'):'3a27c9e3589d403e690c5c643a1fbbc53453a26bbf58d6eeb000216997d7c7a3',str(Q/'manifest.json'):'3c88b8932b294cee9a45d7dbbe9253c058098bd69014635b5e8ccfd85b881ea0',str(Q/'freeze.json'):'904180c46965d0152fe5d5d83fb2202d9781c3a7e425bf1bc6b958a88058e72a',str(E/'persistent-string-promotion-boundary-builder-v4-closure-peer-freeze-collection-v1.json'):'959801aaebb3d5d0e0c9b01867f27ec6eef9339b2d2d5b231131040adcc89fc0',str(C/'persistent-string-promotion-recovery-root-source-review-v9.json'):'4b4fbed3d5112f7c5b28fb9c6124b870a65fb4f5a8ce51a25eefea6c56f5cd37',str(C/'persistent-string-promotion-recovery-independent-source-review-v9.json'):'35dcf1c5ce537f1e9f600a16f345a8e1cc69153596fb9fb0a29116e235f2bbe2'}
for p,h in fixed.items():assert sha(raw(p))==h,p
manifest=doc(H/'manifest.json');assert manifest['checked_file_count']==len(manifest['checked_files'])==37
pins=dict(fixed)
def add_map(values):
 for p,h in values.items():
  assert p not in pins or pins[p]==h,p
  assert sha(raw(p))==h,p;pins[p]=h
add_map(manifest['checked_files'])
child=doc(Q/'manifest.json')
for p,value in child['files'].items():
 assert type(value)is dict and set(value)=={'bytes','sha256'} and type(value['bytes'])is int and len(raw(p))==value['bytes']
add_map({p:value['sha256']for p,value in child['files'].items()});add_map(child['source_pins'])
for p in sorted(P.rglob('*')):
 if p.is_file():pins[str(p)]=sha(raw(p))
# No predecessor/reference map is followed. Only the above declared source/control lists are opened.
a,b=doc(H/'production-integration-results.json'),doc(P/'production-integration-reproduction-results.json');ac,bc=a.pop('cases'),b.pop('cases')
assert a==b and len(ac)==len(bc)==len({x['name']for x in ac})==len({x['name']for x in bc})==81
assert {x['name']:x for x in ac}=={x['name']:x for x in bc}
assert raw(H/'observation-prototype-results.json')==raw(P/'observation-prototype-reproduction-results.json')
routing=doc(P/'production-routing-results.json');assert routing['total']==20 and routing['positive']==5 and routing['refusal']==15
source=raw(H/'materialize_boundary.py');old=raw(E/'persistent-string-promotion-boundary-builder-source-v3/materialize_boundary.py');t,ot=ast.parse(source),ast.parse(old)
defs=lambda t:{n.name:ast.dump(n,include_attributes=False)for n in t.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
a,b=defs(ot),defs(t);changed=[k for k in a if a[k]!=b[k]];unchanged=[k for k in a if a[k]==b[k]]
assert changed==['RetainedSnapshot','retained_pure_functions','source_closure','prepare','materialize']and len(unchanged)==25 and set(b)-set(a)=={'prepared_snapshot'}
for name in ('manifest.json','freeze.json'):
 value=doc(H/name)
 for k in ('execution_authorization','proof_acceptance','full_port_complete','actual_boundary_validated','actual_prepare_or_gate_executed'):assert value[k]is False
candidate=doc(C/'persistent-string-promotion-boundary-builder-source-candidate-v4.json')
for k in ('ready','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'):assert candidate[k]is False
for k in ('actual_boundary_bindings','actual_dispatch','actual_gate','actual_guard_result','root_source_review','independent_source_review'):assert candidate[k]is None
root=doc(C/'persistent-string-promotion-recovery-root-source-review-v9.json');assert len(root)==10 and root['source_review_passed']is True and root['blocking_findings']==[] and len(root['checked_files'])==101
assert root['independent_source_review']==ref(C/'persistent-string-promotion-recovery-independent-source-review-v9.json')
for value in (root,doc(C/'persistent-string-promotion-recovery-independent-source-review-v9.json')):
 assert value['proof_acceptance']is False and value['full_port_complete']is False
report={'schema':'persistent_string_promotion_boundary_builder_independent_source_review_v4','reviewer':'v8_materializer_peer','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'source':ref(H/'materialize_boundary.py'),'source_manifest':ref(H/'manifest.json'),'source_freeze':ref(H/'freeze.json'),'source_candidate':ref(C/'persistent-string-promotion-boundary-builder-source-candidate-v4.json'),
 'source_review_passed':True,'blocking_findings':[],'checked_files':pins,'author_source_control_entries_rehashed':37,'metadata_reference_maps_dereferenced':False,
 'prior_independent_review':ref(C/'persistent-string-promotion-boundary-builder-independent-source-review-v3.json'),
 'changed_existing_definitions':changed,'unchanged_definitions':unchanged,'added_definitions':['prepared_snapshot'],
 'remaining_module_AST_unchanged_except_declared_source_refs_output_and_docstring':True,'canonical_Memory_descriptor_and_Inputs_unchanged':True,
 'binding17_preparation14_seven_tuple_issuance9_gate26_protocols_unchanged':True,'output_generation':'persistent-string-promotion-boundary-bindings-v9',
 'author_prototype_cases_reproduced':74,'author_prototype_reproduction_byte_identical':True,'author_production_cases_reproduced':81,'author_production_named_case_results_exact':True,
 'author_production_byte_identity_not_required_reason':'The source suite iterates an unordered set of unchanged definition names. All81 uniquely named cases and every non-case result field match exactly.',
 'independent_adapter_closure_review':ref(Q/'review.json'),'independent_adapter_closure_cases':55,
 'independent_production_routing_cases':20,'independent_production_routing_results':ref(P/'production-routing-results.json'),
 'source_fixture_revision_preserved':True,'independent_failed_test_attempts':[],'source_freeze_helper_failed_attempts':[{'tool_chunk':'f81a53','phase':'before report or manifest writes','reason':'Evidence index expected a bare digest but child manifest files entries are exact bytes/sha256 descriptors; corrected only this source-evidence adapter.'}],
 'review_narrative':[
 'The live lexical snapshot is independent of canonical Memory.files. All accessors authenticate canonical bytes; bind rehashes without inventing a completed observation. The fixed historical alias never enters Memory pins, buffers or inputs. LF line iteration records only normal completion.',
 'Production prepare explicitly observes canonical Python before imports, then explicitly reads the captured memory.inputs entries through the same snapshot before unchanged full V6 recipe and predecessor predicates.',
 'The selector authenticates pinned V9 outer and standalone helper, selects their identical four-node AST, checks the three fixed constants, and invokes the exact shared closure after full legacy checks. No weaker replacement predicate is used.',
 'All existing Inputs, source_reviews, bundle_checks, later_history, archive/decoder/full-tool-history and preservation predicates remain invoked. All25 other definitions are AST-identical; the full canonical domain and caps are unchanged.',
 'The exact completed snapshot and its dict identity are privately anchored on Memory. A distinct observation copy is checked at prepare completion and materialize retrieval. Missing/replaced/shared views and changed observations refuse; no empty-view fallback or constructor seeding exists.',
 'Materialize uses the same prepared snapshot for the exact shared closure and full unchanged recovery.validate, with the existing issuance and gate protocols. The output/history/gate generation alone moves to bindings-v9.',
 'The two early draft concerns were fixed before final source generation: symmetric canonical bind rehash and a distinct saved observation copy. Old getter and its shared-copy omission witness remain preserved.',
 'Independent routing fixtures use real Memory, adapter, getter, Inputs and selected closure over true-hash fictional buffers, with historical validators deliberately mocked and fictional digest constants explicitly substituted. These test call ordering and identity only; they do not establish full production preparation or boundary validation.',
 'No actual interpreter, physical alias, process, resource, archive, operational input map, full preparation or operational gate was accessed or accepted. Physical V9 Snapshot checks, actual capture/review/issuance/dispatch and recursive kernel audit remain separate obligations.'
 ],
 'all_prior_source_and_failures_preserved':True,'source_only':True,'production_predicate_spies_used_only_in_explicit_routing_fixtures':True,'fixture_only_digest_rebinding_explicit':True,
 'actual_binary_alias_or_operational_input_read':False,'actual_boundary_validated':False,'actual_prepare_or_gate_executed':False,'physical_alias_identity_claimed':False,
 'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
review_ref=save(REPORT,report)
complete={**pins,review_ref['path']:review_ref['sha256']}
mref=save(P/'manifest.json',{'schema':'persistent_string_promotion_boundary_builder_independent_source_manifest_v4','checked_files':complete,'checked_file_count':len(complete),'source_only':True,'source_review_passed':True,'actual_boundary_validated':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
fref=save(P/'freeze.json',{'schema':'persistent_string_promotion_boundary_builder_independent_source_freeze_v4','manifest':mref,'independent_review':review_ref,'source':ref(H/'materialize_boundary.py'),'author_cases_reproduced':155,'independent_cases':75,'source_only':True,'actual_boundary_validated':False,'actual_prepare_or_gate_executed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
for p,h in complete.items():assert sha(raw(p))==h,p
print(json.dumps({'independent_review':review_ref,'manifest':mref,'freeze':fref,'checked_file_count':len(complete),'source_only':True,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
