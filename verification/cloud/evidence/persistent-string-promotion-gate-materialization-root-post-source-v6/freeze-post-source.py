"""Freeze completed static post-helper source only; future issue helper remains separate."""
import hashlib,json
from pathlib import Path
H=Path(__file__).resolve().parent;E=H.parent;C=E.parent
O=E/'persistent-string-promotion-gate-materialization-root-launch-v6'
def raw(path):
    path=Path(path);assert path.is_file()and not path.is_symlink()and path.stat().st_size<=16*2**20;return path.read_bytes()
def sha(value):return hashlib.sha256(value).hexdigest()
def encode(value):return (json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def save(path,value):
    b=encode(value);path.open('xb').write(b);return {'path':str(path),'sha256':sha(b)}
assert sha(raw(O/'review-writer.py'))=='7c8115a46629987a984115b980b5b05fd27e707929825efb071e15c9f55e41d0'
author=json.loads(raw(H/'candidate-test-results.json'));fixtures=json.loads(raw(H/'fixture-checks.json'))
assert author['checks_passed']==43 and fixtures['checks_passed']==165
conservation=json.loads(raw(O/'post-source-conservation.json'))
assert len(conservation['unchanged_definitions'])==25 and conservation['changed_definitions']==['current_base']and len(conservation['changed_module_assignments'])==10
owned=['INTERFACES.md','build-source.py','current_base.py','test-source.py','parameters.template.json','parameters.writer-review-pending.json','parameters.post-resolved.json','fixture-checks.json','fixture-tool-return.json','post-generation-tool-return.json','test-candidate.py','candidate-test-results.json','candidate-test-tool-return.json','freeze-post-source.py']
paths={H/name for name in owned}|{O/name for name in ('review-writer.py','post-command-template.json','build-post-request.py','post-source-conservation.json')}|{Path(p)for p in author['checked_files']}
peer=E/'persistent-string-promotion-gate-materialization-root-post-independent-v6/review.json'
assert sha(raw(peer))=='3a226bf49c7b82046b7509549bc14e1c65039bb980511631103c2328b60c3633'
paths.add(peer)
files={};sizes={}
for p in sorted(paths):
    b=raw(p);files[str(p)]=sha(b);sizes[str(p)]=len(b)
for p,d in author['checked_files'].items():assert files[p]==d
assert not(O/'issue-request.py').exists()
flags={'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
manifest=save(H/'post-candidate-manifest.json',{'schema':'persistent_string_promotion_v6_root_post_source_manifest_v1','files':files,'file_sizes':sizes,'file_count':len(files),'total_bytes':sum(sizes.values()),'owned_source_packet_files':[str(H/name)for name in owned],'generated_post_source_files':conservation['files'],'issue_source_included':False,'runtime_payload_map_read':False,**flags})
freeze=save(H/'post-candidate-freeze.json',{'schema':'persistent_string_promotion_v6_root_post_source_freeze_v1','manifest':manifest,'source':author['source'],'author_fixture_checks':165,'actual_candidate_source_checks':43,'independent_generator_review':{'path':str(peer),'sha256':files[str(peer)]},'concrete_candidate_independent_review_pending':True,'issue_source_pending_actual_capture_acceptance':True,'actual_post_request_or_runtime_executed':False,**flags})
print(json.dumps({'manifest':manifest,'freeze':freeze,'source':author['source'],'file_count':len(files),**flags},sort_keys=True))
