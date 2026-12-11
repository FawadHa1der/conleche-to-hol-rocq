"""Issue a root source-stage contract, not an operational request or acceptance."""
import datetime,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
D=E/'persistent-string-promotion-boundary-selection-v10-draft'
checked={}
def read(p,h):
 p=Path(p);assert p.is_relative_to(C)and not p.is_symlink()
 raw=p.read_bytes();assert len(raw)<=16*2**20 and hashlib.sha256(raw).hexdigest()==h
 checked[str(p)]=h;return json.loads(raw)
def ref(p,h):return {'path':str(p),'sha256':h}
assert sys.flags.isolated and sys.dont_write_bytecode
template_ref=ref(D/'configuration.pending.json','7b56cdd71f7bca1eaf3a38c0d42bacf1ee6aae9249f89eb227c17b9863e2b772')
template=read(**{'p':template_ref['path'],'h':template_ref['sha256']})
proposal_ref=template['known_source_anchors']['root_paths_proposal']
proposal=read(proposal_ref['path'],proposal_ref['sha256'])
core_ref=ref(C/'persistent-string-promotion-v13-post-acceptance-root-source-review-v1.json','4c126a030566baa886566853ce6fc37e9c4f909102e4bd04f4c8abf2934d03e8')
core=read(core_ref['path'],core_ref['sha256']);assert core['source_review_passed']is True and core['blocking_findings']==[] and core['full_port_complete']is False
downstream_ref=ref(C/'persistent-string-promotion-v13-downstream-summary-root-source-review-v1.json','dd69f95b56be15e392b32f1a22ffb97e26a3a5ffb9b7b7479ae94e1aacd18676')
downstream=read(downstream_ref['path'],downstream_ref['sha256']);assert downstream['source_review_passed']is True and downstream['blocking_findings']==[]
clarification_ref=ref(D/'phase-ledger-clarification-v1.json','3fb98b5286e87873671e0df6470bf749f264720cd866e0f2256fa9641b12db13')
read(clarification_ref['path'],clarification_ref['sha256'])
paths=proposal['paths']
assert paths['capture']['DEST']==paths['writer']['DEST']
assert paths['boundary']['CAPSULE']==paths['writer']['CAPSULE']
assert paths['boundary']['REPORT']==paths['writer']['REPORT']
assert paths['boundary']['ROOT_PREPARATION_ACCEPTANCE']==paths['writer']['PREPARATION_ACCEPTANCE']
assert template['limits']['files']==16384 and template['limits']['aggregate_bytes']==2*2**30
assert template['phase_equations']=={'boundary':'S_B = U disjoint-union K','capsule_map_requirement':'U contains S_C and H and the exact reviewed finite capture/scan/source/control closure','captured_preparation':'S_C disjoint-union H','writer':'S_W = U disjoint-union K disjoint-union R'}
record={
 'schema':'promotion_v13_role_pre_selection_static_contract_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_only':True,
 'paths':paths,'phase_equations':template['phase_equations'],'limits':template['limits'],
 'initial_selection_requires_only_fixed_planner_closure':True,
 'contract_nested_descriptors_do_not_expand_initial_selection':True,
 'concrete_capture_embeds_final_binding_and_is_later_control':True,
 'later_control_closure_must_be_explicit_and_reviewed':True,
 'source_references':{'pending_selection_contract':template_ref,'path_proposal':proposal_ref,'downstream_transformer_root':downstream_ref,'core_metadata_transformer_root_for_later_stage':core_ref,'phase_ledger_clarification':clarification_ref},
 'initial_selection_scope':[
  'Exactly planner03 fixed physical projection, known and six resolved static anchors, eight named fixed shallow review maps, four named pending shallow review maps, and the fixed pending template.',
  'Retain every selected path/hash and all 1528 G7 logical obligations plus two exact whole representations. No recursive authoring ledger, implicit descriptor traversal, driver-side additions, path pruning or fabricated positive review.',
  'This acyclic split supersedes the old phase-analysis phrase including concrete capture source in S_C; the frozen analysis stays intact. Resolved configuration, driver output declarations, stat census and driver provenance do not select themselves. They are later provenance controls. Stat values never replace current hash capture or identity checks.'
 ],
 'excluded_until_later':[
  'Concrete capture source and its exact directory, root/peer source reviews, command/terminal templates, source-generation parameters, source resolution provenance, binding, root request and initial preparation confirmer.',
  'Actual capture outputs and generated H, root and independent actual preparation reviews, fresh absence outputs and reviews, concrete boundary source and capsule U/K.',
  'Boundary report R and actual boundary acceptance/terminal controls; concrete writer source/reviews, request, writer-post source/reviews and actual writer outputs.',
  'Core2 metadata adapter and control adapter generic source packets join only an explicitly reviewed later finite control map when required; nested source_references here add no S_C leaves.'
 ],
 'later_required_controls':{
  'capture_source':'Generate after exact initial S_C declaration/census and final binding; exact reviewed source must pin binding SHA and current summaries/MAT. Review complete concrete source and terminal contracts before any operational request.',
  'capture_acceptance':'Retain both exact physical capture passes, identity/journal/time/census checks; authenticate same inventory/preparation/history bytes at parsing. Validate prepare-only summary against S_C plus actual H. No acceptance from source fixtures.',
  'fresh_scan':'Use reviewed collectorV7 and exact root-accepted actual preparation. Preserve13 jobs,12 positive sessions and one genuine null,704 leaders,68 controls. Previous scans or source checks grant no current absence.',
  'capsule_U':'Explicit conflict-free current finite map containing all S_C and actual H, plus exact reviewed capture/scan/source controls. No arbitrary recursive JSON expansion. Charge all final physical leaves and stage metadata; reserve K and R slots before issuance.',
  'boundary':'S_B=U plus exact K, both disjoint. Concrete boundary pins actual capture source; authenticate original and expanded summaries separately, retain existing field comparisons. Report.checked_files must equal S_B.',
  'writer':'S_W=S_B plus actual R, disjoint and counted. Request/issuance and boundary-acceptance controls stay in the existing explicit outer protocol. Reuse exact prepared seven-tuple; no second owner or accounting observation. Validate prepare+validate summary against complete S_W.',
  'post_and_guard':'Metadata post verifies authenticated original and complete writer census before exact materialized-boundary equality; preserve V8 materialized/binding, V7 gate and all terminal/freshness/budget predicates. Root alone dispatches a fresh one-shot gate after actual acceptance and all required reviews.'
 },
 'allocation_obligations':[
  'Physical leaf and aggregate bounds and provider P+I+W+D bound are distinct from total Python heap/RSS. Necessary provider physical maximum is1947615720 bytes; passing it alone is insufficient.',
  'Charge each generated H/K/R and every source/control addition at its stage; preserve exact count slot reservations. Track bootstrap raw duplicates, fixed-policy parses, inventory/maps, compact text/newline/encoded-buffer overlap, current journals and prepared-context references separately.',
  'Every capture and writer retained first pass charges chunks plus joined leaf; second passes stream as reviewed. Boundary comparison also charges its retained-byte slice per block. Provider can retain failed whole132759064 bytes under poison; no GC/reset/exception path releases assumed.',
  'No actual final phase feasibility is asserted before concrete current maps, exact serializer sizes and reviewed live-buffer ledger. All existing sampled RSS/time/reserve guards remain in force.'
 ],
 'root_planner_authorship_clarification':'Root authored planner03 and performed root clearance; independent implementation review was performed by gen5_actual_peer_resume, with prior selection-contract authorship disclosed. The root record is not an independent review.',
 'physical_identity_or_current_absence_observed':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False
}
p=Path(__file__).with_name('contract-v2.json')
with p.open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'contract':ref(p,hashlib.sha256(p.read_bytes()).hexdigest()),'source_metadata_checked':len(checked),'runtime_admission':False,'full_port_complete':False},sort_keys=True))
