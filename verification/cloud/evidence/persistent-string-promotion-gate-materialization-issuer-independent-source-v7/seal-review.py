"""Seal successful finite issuer source review; grant no execution authority."""
import datetime,hashlib,json
from pathlib import Path
O=Path(__file__).resolve().parent;C=O.parents[1]
def ref(p):
 b=p.read_bytes();assert len(b)<=16*1024**2;return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
def save(p,v):
 raw=(json.dumps(v,indent=2,sort_keys=True)+'\n').encode()
 with p.open('xb')as f:f.write(raw)
 return ref(p)
def main():
 d=json.loads((O/'final-checks.json').read_text());assert d['source_review_passed']is True and d['blocking_findings']==[]and d['independent_checks_passed']==83
 pins=dict(d['checked_files'])
 for path,sha in pins.items():assert ref(Path(path))['sha256']==sha
 for p in O.iterdir():
  if p.is_file():pins[str(p)]=ref(p)['sha256']
 manifest=save(O/'manifest.json',{'schema':'persistent_string_promotion_gate_materialization_issuer_independent_manifest_v7','details':ref(O/'final-checks.json'),'checked_files':pins,'checked_file_count':len(pins),'source_review_passed':True,'actual_request_writer_gate_or_proof_executed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
 freeze=save(O/'freeze.json',{'schema':'persistent_string_promotion_gate_materialization_issuer_independent_freeze_v7','manifest':manifest,'details':ref(O/'final-checks.json'),'source':d['source'],'source_review_passed':True,'actual_request_writer_gate_or_proof_executed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
 finalpins={**pins,manifest['path']:manifest['sha256'],freeze['path']:freeze['sha256']}
 record={'schema':'persistent_string_promotion_gate_materialization_issuer_independent_source_review_v7','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'reviewer':'gen5_route_author','scope':'Narrow final source successor of the V6 root writer request issuer. Exact15 literal substitutions including count8190 to16382; only pure five-argument, count and loader expressions exercised. Separate post-helper clearance is unchanged.','source':d['source'],'source_review_passed':True,'blocking_findings':[],'details':ref(O/'final-checks.json'),'author_manifest':d['author_manifest'],'author_freeze':d['author_freeze'],'independent_manifest':manifest,'independent_freeze':freeze,'checked_files':finalpins,'independent_checks_passed':83,'author_checks_bound_not_rerun':6,'verification':{'closed_substitution_rules':15,'changed_literal_occurrences':16,'unchanged_complete_functions':3,'remaining_module_bytes_and_AST_unchanged':True,'five_late_argument_validation_preserved':True,'two_reserved_input_slots_under16384_total':True,'resource_stat_caps_and_exact_dispatch_unchanged':True,'actual_capture_acceptance_descriptor_bound':True},'limitations':['No candidate top-level, issuer helper, request issuance, physical payload/stat census, process/resource read, gate writer or proof command ran.','Only finite source/metadata descriptors were read; nested checked_files and input_refs were not followed. Capturea263 is previously issued root metadata, not a new actual acceptance by this review.','Actual boundary hashes and capsule census remain future issuer inputs. The final post-helper reviewff7f is separate and unchanged.'],'actual_metadata_accepted_by_this_review':False,'actual_request_writer_gate_or_proof_executed':False,'compiler_launch_authorized':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
 path=C/'persistent-string-promotion-gate-materialization-issuer-independent-source-review-v7.json';canonical=save(path,record);save(O/'review.json',record)
 print(json.dumps({'canonical_review':canonical,'manifest':manifest,'freeze':freeze,'checks':83,'checked_files':len(finalpins),'source_review_passed':True,'full_port_complete':False}))
if __name__=='__main__':main()
