"""Seal this finite source-review packet; no runtime source execution."""
from pathlib import Path
import hashlib
import json

R = Path('/workspace/conleche-to-hol-rocq')
O = R/'verification/cloud/evidence/persistent-string-promotion-v13-d12-static-concrete-independent-v1'
CONTENT = ('review.py','audit.json','planner-peer.held.json','review-tool-return.json','seal.py')
OWN = (*CONTENT,'manifest.json','freeze.json','commit-allowlist.txt','seal-tool-return.json')

def describe(path, raw):
    return {'path':str(path),'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)}

def emit(name, value, raw=False):
    data = value if raw else (json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    path = O/name
    with path.open('xb') as output:
        output.write(data)
    return describe(path,data)

def main():
    records = {name:describe(O/name,(O/name).read_bytes()) for name in CONTENT}
    audit = json.loads((O/'audit.json').read_bytes())
    peer = json.loads((O/'planner-peer.held.json').read_bytes())
    actual = json.loads((O/'review-tool-return.json').read_bytes())
    assert audit['source_review_passed'] is peer['source_review_passed'] is True
    assert audit['blocking_findings'] == peer['blocking_findings'] == []
    assert actual['exit_code'] == 0 and actual['chunk_id'] == '06b3af'
    returned = json.loads(actual['output'])
    assert returned['audit'] == records['audit.json'] and returned['held_peer'] == records['planner-peer.held.json']
    assert peer['checked_files'] == audit['actual_checked_files'] and len(peer['checked_files']) == peer['checked_file_count'] == 3
    assert peer['schema'] == 'promotion_v13_concrete_retry_planner_independent_source_review_v1'
    assert peer['offline_concrete_checks'] == {k:records['audit.json'][k] for k in ('path','sha256')}
    for path,value in audit['checked_source_metadata'].items():
        data = Path(path).read_bytes()
        assert hashlib.sha256(data).hexdigest() == value['sha256'] and len(data) == value['bytes']
    assert all(peer[k] is False and audit[k] is False for k in ('execution_authorization','runtime_admission','proof_acceptance','full_port_complete'))
    allowlist = emit('commit-allowlist.txt',(''.join(str((O/name).relative_to(R))+'\n' for name in sorted(OWN))).encode(),True)
    manifest = emit('manifest.json',{'schema':'promotion_v13_D12_concrete_static_peer_manifest_v1','source_review_passed':True,'selected_files':records,'selected_file_count':len(records),'selected_file_bytes':sum(v['bytes'] for v in records.values()),'own_finite_files':list(OWN),'own_packet_count':len(OWN),'selected_audit':records['audit.json'],'selected_held_peer':records['planner-peer.held.json'],'canonical_peer_destination':audit['canonical_peer_destination'],'checked_files':peer['checked_files'],'source_metadata_rehashed_count':len(audit['checked_source_metadata']),'trailing_control_records':['manifest.json','freeze.json','commit-allowlist.txt','seal-tool-return.json'],'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False})
    freeze = emit('freeze.json',{'schema':'promotion_v13_D12_concrete_static_peer_freeze_v1','source_review_passed':True,'manifest':manifest,'commit_allowlist':allowlist,'own_packet_count':len(OWN),'held_peer':records['planner-peer.held.json'],'checked_file_count':3,'canonical_peer_written':False,'actual_final_SC_count':None,'actual_final_SC_bytes':None,'generated_planner_driver_or_MAT_executed':False,'selected_payload_read_or_stat_performed':False,'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False})
    print(json.dumps({'manifest':manifest,'freeze':freeze,'commit_allowlist':allowlist,'held_peer':records['planner-peer.held.json'],'audit':records['audit.json'],'own_packet_count':len(OWN),'source_review_passed':True,'trailing_actual_seal_return':'seal-tool-return.json'},sort_keys=True))

if __name__ == '__main__':
    main()
