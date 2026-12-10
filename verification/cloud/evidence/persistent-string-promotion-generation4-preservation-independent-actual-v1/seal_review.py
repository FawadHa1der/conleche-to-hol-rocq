"""Seal exact13 preservation metadata review. Archive pin is descriptor-only, never opened here."""
import datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=Path(__file__).parent;ARCHIVE=E/'persistent-string-promotion-failure-v4/whole-failed-generation.tar.gz';CANONICAL=R/'rocq/AguaLArenaPoolCopy0Loop.v';checked={}
def raw(p,h=None):
    p=Path(p);assert p!=ARCHIVE and p!=CANONICAL and p.stat().st_size<=64*2**20;b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h;assert str(p)not in checked or checked[str(p)]==d;checked[str(p)]=d;return b
def ref(p,h):return {'path':str(p),'sha256':h}
def put(p,v):
    b=(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    with p.open('xb')as f:f.write(b)
    d=hashlib.sha256(b).hexdigest();checked[str(p)]=d;return ref(p,d)
details=json.loads(raw(H/'review-details.json','771c2d36cd0d5ce19ce159e7c637db47031cfb25302a5589cf21c63fbb7060fe'))
assert details['metadata_review_passed']is True and details['blocking_findings']==[]and details['check_count']==39
assert details['independent_archive_payload_rehash_performed']is False and details['independent_archive_decode_or_tar_member_byte_read_performed']is False and details['live_canonical_source_opened_or_old_hash_asserted']is False
for p,h in details['metadata_and_source_files_independently_hashed'].items():raw(p,h)
names=['review_metadata.py','review_metadata.attempt01.py','attempt01.stdout.json','attempt01.stderr.txt','attempt01-tool-collection.json','attempt01-correction.json','attempt02.stdout.json','attempt02.stderr.txt','attempt02-tool-collection.json','seal_review.py']
for name in names:raw(H/name)
assert str(ARCHIVE)not in checked and str(CANONICAL)not in checked
archive=details['archive_descriptor_only'];assert archive['path']==str(ARCHIVE);descriptor_only={str(ARCHIVE):archive['sha256']}
metadata_checked=dict(checked);checked.update(descriptor_only);stamp=datetime.datetime.now(datetime.timezone.utc).isoformat()
manifest=put(H/'manifest.json',{'schema':'promotion_generation4_preservation_independent_actual_metadata_manifest_v1','recorded_utc':stamp,'metadata_and_source_files_independently_hashed':metadata_checked,'authenticated_descriptor_only_pins_not_peer_byte_rechecks':descriptor_only,'checked_files':dict(checked),'scope_details':ref(H/'review-details.json','771c2d36cd0d5ce19ce159e7c637db47031cfb25302a5589cf21c63fbb7060fe'),'archive_independently_rehashed_or_decoded_by_peer':False,'proof_acceptance':False,'full_port_complete':False})
freeze=put(H/'freeze.json',{'schema':'promotion_generation4_preservation_independent_actual_metadata_freeze_v1','recorded_utc':stamp,'manifest':manifest,'scope_details':ref(H/'review-details.json','771c2d36cd0d5ce19ce159e7c637db47031cfb25302a5589cf21c63fbb7060fe'),'archive_pin_basis':'Receipt/manifest/stdout and separately root-rehashed bytes; no peer archive byte read. Later boundary must independently capture this input.','proof_acceptance':False,'full_port_complete':False})
report={'schema':'persistent_string_promotion_later_failure_preservation_review_v7','reviewer':'v8_binder_resume','recorded_utc':stamp,'failed_collection':details['original_failed_collection'],'whole_generation_manifest':details['manifest'],'preservation_collections':[details['successful_preservation_collection']],'checked_files':dict(checked),'whole_generation_preserved':True,'originals_unchanged':True,'usable_as_origin':False,'blocking_findings':[],'proof_acceptance':False,'full_port_complete':False}
assert len(report)==13 and str(CANONICAL)not in report['checked_files']
review=put(C/'persistent-string-promotion-generation4-preservation-independent-actual-review-v1.json',report)
print(json.dumps({'review':review,'manifest':manifest,'freeze':freeze,'details':ref(H/'review-details.json','771c2d36cd0d5ce19ce159e7c637db47031cfb25302a5589cf21c63fbb7060fe'),'exact_record_fields':13,'metadata_source_files_independently_hashed':len(metadata_checked),'archive_descriptor_only_pin_count':1,'checked_file_count':len(report['checked_files']),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
