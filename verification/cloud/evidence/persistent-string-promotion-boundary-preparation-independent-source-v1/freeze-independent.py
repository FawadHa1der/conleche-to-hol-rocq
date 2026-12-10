"""Freeze independent SOURCE evidence, following only declared source/control maps."""
import datetime,hashlib,json,stat,sys
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');E=C/'evidence'
A=E/'persistent-string-promotion-boundary-preparation-source-v1';I=E/'persistent-string-promotion-boundary-preparation-independent-source-v1'
REPORT=C/'persistent-string-promotion-boundary-preparation-independent-source-review-v1.json'
assert len(sys.argv)==3
ADDENDUM=Path(sys.argv[1]);ADDENDUM_SHA=sys.argv[2]
assert ADDENDUM.parent==E and ADDENDUM.name.startswith('persistent-string-promotion-boundary-preparation-source-')
checked={}
def read(p,d=None):
    assert p.is_absolute() and not p.is_symlink() and stat.S_ISREG(p.stat().st_mode)
    b=p.read_bytes();observed=hashlib.sha256(b).hexdigest()
    if d is not None:assert observed==d,(p,observed,d)
    checked[str(p)]=observed;return b

def pin(p):return {'path':str(p),'sha256':checked[str(p)]}
def write(p,value):
    raw=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    with p.open('xb')as f:f.write(raw)
    checked[str(p)]=hashlib.sha256(raw).hexdigest();return pin(p)
manifest=json.loads(read(A/'manifest.json','14645859637136690962d3ed133156aa81ce47be6df98f9c69c21e324c687acd'))
assert manifest['file_count']==len(manifest['checked_files'])==22
for p,d in manifest['checked_files'].items():read(Path(p),d)
read(A/'freeze.json','5eb3e99a6d2037c0b1d0cbedf55286c65dd2f330e4f454171bdacbe68cdef189')
candidate=C/'persistent-string-promotion-boundary-preparation-source-candidate-v1.json'
read(candidate,'a5ff0bff3fe06cc4259bbca63dbacc12b1e4524dad29a989409ac994d21edc11')
author_collection=E/'persistent-string-promotion-boundary-preparation-source-freeze-collection-v1.json'
read(author_collection,'4a906ac8457033acdfe00e427afc68e5b5b19a4c23c1518f74913d882b768445')
addendum=json.loads(read(ADDENDUM,ADDENDUM_SHA))
assert addendum['proof_acceptance']is False and addendum['full_port_complete']is False
# No nested actual refs in source/control objects are followed.
for p in sorted(I.iterdir()):
    if p.name not in ('manifest.json','freeze.json'):
        assert p.is_file();read(p)
core=json.loads((I/'independent-final-results.json').read_text());assert core['count']==78 and core['all_passed']is True
chrono=json.loads((I/'final-chronology-regression.json').read_text());assert len(chrono['cases'])==2 and all(not x['request_passed_chronology_stage']for x in chrono['cases'])
templates=json.loads((I/'template-results.json').read_text());assert templates['count']==16 and templates['all_passed']is True
reproduced=json.loads((I/'author-reproduction.json').read_text());assert reproduced['reproduced_result']['total']==45
manifest_ref=write(I/'manifest.json',{'schema':'persistent_string_promotion_boundary_preparation_independent_source_manifest_v1','checked_files':dict(sorted(checked.items())),'file_count':len(checked),'independent_core_check_count':78,'independent_chronology_main_regression_count':2,'independent_template_check_count':16,'reproduced_author_check_count':45,'actual_binding_read_during_review':False,'actual_selected_input_bytes_read_during_review':False,'actual_preparation_accepted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze_ref=write(I/'freeze.json',{'schema':'persistent_string_promotion_boundary_preparation_independent_source_freeze_v1','manifest':manifest_ref,'source':pin(A/'prepare.py'),'author_source_freeze':pin(A/'freeze.json'),'bootstrap_scope_addendum':pin(ADDENDUM),'source_review_passed':True,'blocking_findings':[],'proof_acceptance':False,'full_port_complete':False})
report={'schema':'persistent_string_promotion_boundary_preparation_independent_source_review_v1','issuer':'independent_reviewer','reviewer_agent':'/root/v8_binder_resume','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'source_review_passed','source_review_passed':True,'blocking_findings':[],'source':pin(A/'prepare.py'),'source_candidate':pin(candidate),'source_manifest':pin(A/'manifest.json'),'source_freeze':pin(A/'freeze.json'),'bootstrap_scope_addendum':pin(ADDENDUM),'independent_manifest':manifest_ref,'independent_freeze':freeze_ref,'checked_files':dict(sorted(checked.items())),'independent_core_check_count':78,'independent_chronology_main_regression_count':2,'independent_template_check_count':16,'independent_total_check_count':96,'reproduced_author_check_count':45,'checks':{'cap_and_exact_census_enforced_for_main_input_passes':True,'canonical_single_link_leaves_and_real_ancestors':True,'opened_fd_and_final_identity_checks':True,'all_original_inputs_first_retained_then_full_streamed_reread':True,'exact_frozen_V3_full_prepare_called_without_replacement_in_production':True,'original_binding_map_and_supplied_vector_order_preserved':True,'exclusive_outputs_and_failure_evidence':True,'root_request_provenance_chronology_without_TTL':True,'closed_request_command_collection_outcome_templates':True,'prior_drafts_harness_failure_and_chronology_counterexample_preserved':True},'scope_limits':['This review is source and fictional filesystem evidence only; actual full preparation remains untested here.','The exact V3 production prepare was executed only on an empty fictional binding and refused, without a substitute. No positive full-prepare acceptance is claimed.','Trusted existing dispatch bootstrap verifies fixed canonical Python and source before main inventory. Its Python read streams retain=False without a size cap. Main selected-input passes enforce unchanged caps before reading; this is not a universal no-read-before-preflight claim.','Reviewer previously prepared binding metadata and pure materializer V1/V2, but did not implement this physical runner. Actual binding and payload leaves were not read during this independent runner review.','No actual process/resource scan, gate, materialize, proof/compiler command or physical Python alias observation occurred.'],'actual_binding_read_during_review':False,'actual_selected_input_bytes_read_during_review':False,'actual_preparation_accepted':False,'actual_guard_invoked':False,'gate_issued':False,'compiler_launch_authorized':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
report_ref=write(REPORT,report)
for p,d in checked.items():assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==d
print(json.dumps({'review':report_ref,'manifest':manifest_ref,'freeze':freeze_ref,'checked_file_count':len(report['checked_files']),'independent_checks':96,'author_checks_reproduced':45,'source_review_passed':True,'blocking_findings':[],'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
