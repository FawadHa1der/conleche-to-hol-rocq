import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';D=Path(__file__).parent
def raw(p):p=Path(p);assert p.is_relative_to(C)and not p.is_symlink();b=p.read_bytes();assert len(b)<=32*2**20;return b
def sha(p):return hashlib.sha256(raw(p)).hexdigest()
def save(p,v):
 with p.open('x')as f:json.dump(v,f,indent=2,sort_keys=True);f.write('\n')
pins={
 str(D/'observe.py'):'87223ef03f0d5df5d85451586e2d919cd89ef433c52e8761aa1de0be97983758',
 str(E/'persistent-string-promotion-boundary-preparation-source-v8/prepare.py'):'ffc406b39946977a52a1b3e370bee871b35c5074d588979a54d1e683b3a73f15',
 str(E/'persistent-string-promotion-gate-materialization-source-v5/materialize.py'):'de5a060168f8a68851948289f20daa191035bfb0f0da35daae5a2301f67eae77',
 str(E/'persistent-string-promotion-final-boundary-review-source-v5/canonical_capture.py'):'7453207d8d8939fd809dc0347963d9734e153dae2edabb8ecc4769aee51c51c4',
 str(E/'persistent-string-promotion-targeted-compact-metadata-source-v1/compact_metadata.py'):'fbe5fc8b5773b8f89df1565cdc5199b3713ad966f3879eb7805bbda7e77d1962',
 str(E/'persistent-string-promotion-v13-selection-phase-admission-source-v1/serializer-forecast-source-v1/serializer_lengths.py'):'04a91a9989338e9c23361f1fcd4aa5017f023fb6e385b14b7f91d84aeac5cbcc',
 str(E/'persistent-string-promotion-v13-initial-selection-census-phase-review-v1/serializer-independent-v1/review.json'):'cd36fe6f8abddd9318c6bd18d6901ceb07b049400ec875520187593be16f9475',
 str(C/'persistent-string-promotion-v13-initial-selection-root-source-observation-v1.json'):'66f06d30745297cb98a37c43d60b842473e04daa9e435e79f71aebe197c0e2d1',
 str(E/'persistent-string-promotion-boundary-selection-v10-draft/source-resolution-observation-v1/declaration.json'):'9bf8e5511c451c00be6143ba69927498a30493ff12f9e69336b184ccae0295dd',
 str(E/'persistent-string-promotion-boundary-selection-v10-draft/source-resolution-observation-v1/stat-census.json'):'b9183dfb4e33e6e648e257fb4f9961b568f9a8441ec32c57b1abd32eb8d02a63',
}
for p,h in pins.items():assert sha(p)==h
own=['observe.py','test_observe.py','test_observe_v2.py','source-checks.json','source-checks-v2.json','tests-initial-tool-return.json','tests-final-tool-return.json','README.md','seal.py']
for name in own:pins[str(D/name)]=sha(D/name)
checks=json.loads(raw(D/'source-checks-v2.json'));assert checks['check_count']==104 and checks['production_main_called']is checks['payload_stat_called']is checks['payload_contents_read']is False
status={'schema':'promotion_v13_advisory_identity_width_held_source_status_v1','source':{'path':str(D/'observe.py'),'sha256':sha(D/'observe.py')},'author_fictional_checks':104,'status':'HELD_PENDING_INDEPENDENT_AND_ROOT_SOURCE_REVIEW','current_SC_count_bound':15714,'current_SC_bytes_bound':1879111469,'actual_selected_leaf_or_ancestor_stat_performed':False,'production_main_called':False,'operational_output_generation_created':False,'runtime_input_map_modified':False,'final_phase_budget_admitted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(D/'source-status.json',status);pins[str(D/'source-status.json')]=sha(D/'source-status.json')
manifest={'schema':'promotion_v13_advisory_identity_width_source_manifest_v1','files':dict(sorted(pins.items())),'file_count':len(pins),'source_metadata_bytes':sum(len(raw(p))for p in pins),'actual_payload_or_stat_operation':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(D/'manifest.json',manifest)
freeze={'schema':'promotion_v13_advisory_identity_width_source_freeze_v1','manifest':{'path':str(D/'manifest.json'),'sha256':sha(D/'manifest.json')},'selected_source':status['source'],'source_status':{'path':str(D/'source-status.json'),'sha256':sha(D/'source-status.json')},'author_fictional_checks':104,'actual_payload_or_stat_operation':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(D/'freeze.json',freeze)
allow={str((D/name).relative_to(R))for name in own+['source-status.json','manifest.json','freeze.json','seal-tool-return.json','commit-allowlist.txt']}
with (D/'commit-allowlist.txt').open('x')as f:f.write('\n'.join(sorted(allow))+'\n')
print(json.dumps({'selected_source_sha256':sha(D/'observe.py'),'manifest_sha256':sha(D/'manifest.json'),'freeze_sha256':sha(D/'freeze.json'),'source_metadata_files':len(pins),'commit_files':len(allow),'commit_allowlist_sha256':sha(D/'commit-allowlist.txt'),'production_main_called':False,'full_port_complete':False},sort_keys=True))
