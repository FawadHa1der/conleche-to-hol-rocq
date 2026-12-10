"""Seal the bounded metadata-only review; do not rehash any archive or runtime payload."""
import datetime,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq'); C=R/'verification/cloud'; E=C/'evidence'; H=Path(__file__).parent
ARCHIVE=E/'persistent-string-promotion-failure-v4/whole-failed-generation.tar.gz'
CANONICAL=R/'rocq/AguaLArenaPoolCopy0Loop.v'
def sha(b):return hashlib.sha256(b).hexdigest()
def identity(st):return tuple(getattr(st,'st_'+k)for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns'))
def read(p,h=None):
    p=Path(p);assert p.is_relative_to(C) and p not in (ARCHIVE,CANONICAL)
    st=p.lstat();assert stat.S_ISREG(st.st_mode) and st.st_nlink==1 and p.resolve(strict=True)==p and st.st_size<=64*2**20
    b=p.read_bytes();assert identity(p.lstat())==identity(st)
    if h is not None:assert sha(b)==h,str(p)
    return b
def save(p,o):
    with p.open('x')as f:json.dump(o,f,sort_keys=True,indent=2,allow_nan=False);f.write('\n')
    return {'path':str(p),'sha256':sha(read(p))}
detail_path=H/'review-details.json';detail_sha='e50fa6cb9d9e5c93ecfbab42519e9e091739d1a88c583eecc935811591c75159'
d=json.loads(read(detail_path,detail_sha));assert d['metadata_review_passed']is True and d['check_count']==23 and d['blocking_findings']==[]
assert d['failed_tool_session']is None and d['actual_terminal_exit_code']==1 and d['actual_terminal_chunk']=='3c7b87'
assert d['independent_archive_payload_read_hash_or_decode']is False and d['live_canonical_source_opened_or_old_hash_asserted']is False
metadata=dict(d['metadata_and_source_files_independently_hashed'])
for p,h in metadata.items():read(p,h)
for name in ('review_metadata.py','review_metadata.attempt01.py','attempt01-tool-collection.json','review-tool-collection.json','attempt01-correction.json','review-details.json','seal_review.py','seal_review.attempt01.py','seal-attempt01-tool-collection.json','seal-attempt01-correction.json'):
    p=H/name;metadata[str(p)]=sha(read(p))
archive=d['archive_descriptor_only'];assert archive['path']==str(ARCHIVE) and archive['sha256']=='8d273cca4b401d34896fe8e0f641aaafc0d9d306640fa98aea4847741e43e499' and archive['bytes']==44581916
descriptor_pins={archive['path']:archive['sha256']}; checked={**metadata,**descriptor_pins};now=datetime.datetime.now(datetime.timezone.utc).isoformat()
manifest=save(H/'manifest.json',{'schema':'promotion_generation4_failed_preservation_independent_metadata_manifest_v1','recorded_utc':now,'metadata_and_source_files_independently_hashed':metadata,'authenticated_descriptor_only_pins_not_peer_byte_rechecks':descriptor_pins,'checked_files':checked,'scope_details':{'path':str(detail_path),'sha256':detail_sha},'archive_independently_rehashed_or_decoded_by_peer':False,'proof_acceptance':False,'full_port_complete':False})
freeze=save(H/'freeze.json',{'schema':'promotion_generation4_failed_preservation_independent_metadata_freeze_v1','recorded_utc':now,'manifest':manifest,'scope_details':{'path':str(detail_path),'sha256':detail_sha},'archive_pin_basis':'Authenticated successful worker manifest/receipt and bound root digest recheck; not peer archive byte read or decode.','proof_acceptance':False,'full_port_complete':False})
checked[manifest['path']]=manifest['sha256'];checked[freeze['path']]=freeze['sha256']
review={'schema':'persistent_string_promotion_later_failure_preservation_review_v7','reviewer':'v8_binder_resume','recorded_utc':now,'failed_collection':d['failed_collection'],'whole_generation_manifest':d['whole_generation_manifest'],'preservation_collections':d['successful_preservation_collections'],'checked_files':checked,'whole_generation_preserved':True,'originals_unchanged':True,'usable_as_origin':False,'blocking_findings':[],'proof_acceptance':False,'full_port_complete':False}
assert len(review)==13 and str(CANONICAL)not in checked
for value in [review['failed_collection'],review['whole_generation_manifest'],*review['preservation_collections']]:assert checked.get(value['path'])==value['sha256']
report=save(C/'persistent-string-promotion-generation4-preservation-attempt01-independent-actual-review-v1.json',review)
print(json.dumps({'report':report,'manifest':manifest,'freeze':freeze,'checked_files':len(checked),'metadata_files':len(metadata),'descriptor_only_pins':descriptor_pins,'all_passed':True},sort_keys=True))
