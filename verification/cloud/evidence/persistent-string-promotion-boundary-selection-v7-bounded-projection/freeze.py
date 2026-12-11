"""Freeze only this bounded generated-metadata projection and its evidence."""
import datetime
import hashlib
import json
import stat
from pathlib import Path

D = Path(__file__).parent
LIMIT = 16 * 2**20
def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()
def read(path):
    before = path.lstat()
    assert stat.S_ISREG(before.st_mode) and before.st_nlink == 1
    assert before.st_size <= LIMIT and path.resolve() == path
    raw = path.read_bytes()
    after = path.lstat()
    for key in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'):
        assert getattr(before,key) == getattr(after,key)
    return raw
def descriptor(path):
    raw = read(path)
    return {'path':str(path),'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)}
def save(name, value):
    path = D / name
    raw = encode(value)
    assert len(raw) <= LIMIT
    with path.open('xb') as out:
        out.write(raw)
    return descriptor(path)

index = json.loads(read(D/'bounded-closure.json'))
assert index['schema'] == 'persistent_string_promotion_selection_v7_bounded_closure_projection_v1'
assert index['binding']['sha256'] == 'e1a168fdf3ebc5b3cbcef2b9cf6103eeeca3cee4e3ada103fb4262d92fb0f683'
assert index['original_current_file_bytes_rehashed_by_reconstruction'] is False
assert index['oversized_original_report_opened_by_reconstruction'] is False
assert len(index['origin_parts']) == 15
for ref in index['origin_parts']:
    assert descriptor(Path(ref['path'])) == ref
contract = {
    'schema':'persistent_string_promotion_selection_v7_bounded_projection_contract_v1',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'bounded_index':descriptor(D/'bounded-closure.json'),
    'validation':descriptor(D/'reconstruction-validation.json'),
    'binding':index['binding'],
    'original_generated_report_declared_and_reconstructed':index['original_generated_report'],
    'original_generated_report_current_bytes_independently_rehashed':False,
    'scope':'Exact generated report data reconstructed from bounded selected metadata; sorted origin parts reproduce the recorded pretty-JSON digest in memory. The oversized original remains frozen and is not a physical read target in this packet.',
    'separate_peer_probe_incident_must_remain_disclosed':True,
    'metadata_leaf_read_limit_bytes':LIMIT,
    'projection_part_limit_bytes':8*2**20,
    'input_count':7570,
    'selected_input_hashes_or_binding_changed':False,
    'selected_leaf_census_repeated':False,
    'current_process_absence_claim':False,
    'ordinary_job_added':False,
    'actual_prepare_executed':False,
    'selected_payload_contents_read':False,
    'compiler_executed':False,
    'proof_acceptance':False,
    'full_port_complete':False,
}
save('contract.json',contract)
names = ['reconstruct.py','freeze.py','bounded-closure.json','reconstruction-validation.json','reconstruction-tool-collection.json','contract.json'] + ['origins-part%03d.json'%i for i in range(1,16)]
refs = [descriptor(D/name) for name in names]
assert len(refs) == 21
manifest = save('manifest.json',{
    'schema':'persistent_string_promotion_selection_v7_bounded_projection_manifest_v1',
    'checked_files':{r['path']:r['sha256'] for r in refs},
    'file_refs':refs,
    'file_count':len(refs),
    'all_checked_files_at_most_16_mib':True,
    'original_generated_report_excluded_from_checked_files':True,
    'proof_acceptance':False,
    'full_port_complete':False,
})
frozen = save('projection-freeze.json',{
    'schema':'persistent_string_promotion_selection_v7_bounded_projection_freeze_v1',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'manifest':manifest,
    'bounded_index':descriptor(D/'bounded-closure.json'),
    'validation':descriptor(D/'reconstruction-validation.json'),
    'binding':index['binding'],
    'original_report_sha256_declared_and_reconstructed':index['original_generated_report']['sha256'],
    'original_report_current_bytes_rehashed':False,
    'file_count':len(refs),
    'all_checked_files_at_most_16_mib':True,
    'actual_prepare_executed':False,
    'compiler_executed':False,
    'proof_acceptance':False,
    'full_port_complete':False,
})
print(json.dumps({'manifest':manifest,'freeze':frozen,'source':descriptor(D/'reconstruct.py'),'contract':descriptor(D/'contract.json'),'file_count':len(refs),'full_port_complete':False},sort_keys=True))
