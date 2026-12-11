"""Seal finite details first, then publish canonical reviews outside their own dependency freeze."""
import datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-gate-materialization-root-post-independent-source-v8-final'
def desc(p):
 b=p.read_bytes();return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def ref(p):
 d=desc(p);return {k:d[k]for k in ('path','sha256')}
def save(p,v):
 b=(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
d=json.loads((H/'details.json').read_bytes());assert desc(H/'details.json')['sha256']=='19a5c50a2fc68f8c6e46b30ca073781640ca69b1f81cad19ab5fa7e6de2ff9b3'
pins={}
for p,sha in d['checked_files'].items():
 row=desc(Path(p));assert row['sha256']==sha;pins[p]=row
for p in [H/'details.json',H/'review-tool-return.json',Path(__file__)]:pins[str(p)]=desc(p)
assert json.loads((H/'review-tool-return.json').read_bytes())['tool_result']['exit_code']==0
assert d['exact_four_source_reproduction']is True and d['check_count']==169
m=save(H/'manifest.json',{'schema':'persistent_string_promotion_v8_concrete_post_issuer_independent_manifest_v1','files':dict(sorted(pins.items())),'file_count':len(pins),'canonical_reviews_published_after_this_freeze':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
f=save(H/'freeze.json',{'schema':'persistent_string_promotion_v8_concrete_post_issuer_independent_freeze_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'manifest':m,'details':ref(H/'details.json'),'finite_files_verified':len(pins),'all_four_sources_reproduced':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
checked={**d['checked_files'],str(H/'details.json'):desc(H/'details.json')['sha256'],m['path']:m['sha256'],f['path']:f['sha256']}
op=C/'persistent-string-promotion-gate-materialization-root-post-independent-source-review-v7.json'
oi=C/'persistent-string-promotion-gate-materialization-issuer-independent-source-review-v7.json'
post=json.loads(op.read_bytes());issue=json.loads(oi.read_bytes());post_keys=set(post);issue_keys=set(issue)
post.update(schema='persistent_string_promotion_root_post_v8_final_independent_source_review_v1',actual_capture_acceptance_resolved=True,source_review_passed=True,blocking_findings=[],checked_files=dict(sorted(checked.items())),checks=d['checks'],checks_count=d['check_count'],generator_and_projection_prior_review=d['generator_and_projection_prior_review'],scope='Final parent-authored post helper, post-command template and build-post-request reconstructed byte-for-byte from independently cleared V8 generator with externally root-cleared writerV5 pins. Existing actual preparationa263 and guardc2f remain unchanged. The companion issuer has a separate canonical source-review record sharing this finite details packet. Writer algorithm was not reviewed here; its bytes/templates were hashed solely as externally cleared dependencies. No operational post/writer/gate, process/resource read or selected payload ran.')
assert set(post)==post_keys
issue.update(schema='persistent_string_promotion_gate_materialization_issuer_independent_source_review_v8',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),reviewer='held_draft_independent',source_review_passed=True,blocking_findings=[],checked_files=dict(sorted(checked.items())),author_checks_bound_not_rerun=d['author_checks_bound_not_rerun'],author_freeze=d['author_freeze'],author_manifest=d['author_manifest'],details=ref(H/'details.json'),independent_checks_passed=d['check_count'],independent_manifest=m,independent_freeze=f,source=d['sources']['issue-request.py'],scope='Narrow final source successor of the frozen V7 root writer request issuer. Exact11 substitution rules/12 literal occurrences, all3 functions and complete remaining module logic conserved. Source reproduced using real parameters and externally approved writerV5 root clearance. Separate post-helper source clearance is issued alongside this review; no operational entry point executes.',limitations=['No candidate top-level, issuer helper, request issuance, physical payload/stat census, process/resource read, gate writer or proof command ran.','Only finite source/metadata descriptors were read; nested checked_files and input_refs were not recursively followed. Capturea263 is prior root metadata, not a new actual acceptance by this review.','Actual retry boundary hashes and capsule census remain future issuer inputs. WriterV5 algorithm was not independently reviewed here because this reviewer authored it; separate external writer root767ba is authenticated.'],verification={'actual_capture_acceptance_descriptor_bound':True,'changed_literal_occurrences':12,'closed_substitution_rules':11,'five_late_argument_validation_preserved':True,'remaining_module_bytes_and_AST_unchanged':True,'resource_stat_caps_and_exact_dispatch_unchanged':True,'two_reserved_input_slots_under16384_total':True,'unchanged_complete_functions':3})
assert set(issue)==issue_keys
for r in (post,issue):
 assert r['execution_authorization']is False and r['proof_acceptance']is False and r['full_port_complete']is False
postref=save(C/'persistent-string-promotion-gate-materialization-root-post-independent-source-review-v8.json',post)
issueref=save(C/'persistent-string-promotion-gate-materialization-issuer-independent-source-review-v8.json',issue)
print(json.dumps({'post_review':postref,'issuer_review':issueref,'manifest':m,'freeze':f,'finite_files':len(pins),'full_port_complete':False},sort_keys=True))

