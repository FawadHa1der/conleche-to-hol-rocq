"""Seal the finite additive issuer source packet; never execute its issuer."""
import hashlib,json
from pathlib import Path
O=Path(__file__).parent.resolve()
def put(name,obj):
 b=(json.dumps(obj,indent=2,sort_keys=True)+'\n').encode();p=O/name
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
names=['build.draft01.py','build.draft02.py','build.draft03.py','build.draft04.py','author02.py','author03.py','author04.py','author04b.py','generate_pending.py','resolve_actual.py','resolve_actual04.py','test_build.py','test_build04.py','author_test04.py','adapter.proposal-v2.held.py','issue-request.pending.py','issue-request.held.py','parameters.pending.json','parameters.resolved.json','pending-metadata.json','pending-source-generation.json','resolved-source-generation.json','review-resolution.parameters.json','test-results.json','test04-results.json','source01-tool-return.json','source02-tool-return.json','source03-tool-return.json','source04-tool-return.json','source04-author-attempt01-tool-return.json','pending-generation-tool-return.json','tests-start.json','tests-terminal.json','test04-author-tool-return.json','test04-start.json','test04-terminal.json','actual-resolution-attempt01-tool-return.json','actual-resolution-tool-return.json','README.md','seal.py']
pins={str(O/name):hashlib.sha256((O/name).read_bytes()).hexdigest()for name in names}
tests=json.loads((O/'test04-results.json').read_bytes());report=json.loads((O/'resolved-source-generation.json').read_bytes())
assert tests['source_tests_passed']is True and tests['check_count']==142 and tests['semantic_rejection_count']==100
assert tests['source']['sha256']==pins[str(O/'build.draft04.py')]=='cf9b46195fd699132167ab21993495e76c45e9a2b27d764c86ab991968a22fc6'
assert report['candidate_sha256']==pins[str(O/'issue-request.held.py')]==pins[str(O/'issue-request.pending.py')]=='5cac0fe823ab1345f7a27df315d1d77719a7ab2b76edba64ae4de7a5d92eb93b'
for p,h in report['checked_source_metadata'].items():assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==h;pins[p]=h
manifest=put('manifest.json',{'schema':'promotion_v13_retry_issuer_source_manifest_v1','selected_source':tests['source'],'held_candidate':{'path':str(O/'issue-request.held.py'),'sha256':report['candidate_sha256']},'checked_files':dict(sorted(pins.items())),'own_packet_allowlist':names,'actual_capture_root':report['capture_root_source_review'],'actual_capture_peer':report['capture_independent_source_review'],'issuer_imported_or_executed':False,'actual_target_writes':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=put('freeze.json',{'schema':'promotion_v13_retry_issuer_source_freeze_v1','manifest':manifest,'manifest_pin_count':len(pins),'source_only':True,'issuer_imported_or_executed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':manifest,'freeze':freeze,'pins':len(pins),'held_candidate_sha256':report['candidate_sha256'],'actual_target_writes':False},sort_keys=True))
