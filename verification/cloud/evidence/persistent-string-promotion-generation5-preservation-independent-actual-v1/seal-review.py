"""Seal exact13 independent preservation review after finite metadata verification."""
import datetime,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=Path(__file__).parent;A=E/'persistent-string-promotion-generation5-preservation-actual-v1';D=E/'persistent-string-promotion-failure-v5';checked={}
def raw(p,h=None):
 p=Path(p);s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1 and p.resolve(strict=True)==p
 b=p.read_bytes();after=p.lstat();assert all(getattr(s,k)==getattr(after,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'))
 digest=hashlib.sha256(b).hexdigest();assert h is None or digest==h,(str(p),digest,h)
 assert str(p)not in checked or checked[str(p)]==digest;checked[str(p)]=digest;return b
def doc(p,h=None):return json.loads(raw(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def put(p,v):
 b=(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 checked[str(p)]=hashlib.sha256(b).hexdigest();return ref(p)
details=doc(H/'resume-review-details.json','d204a3c16b313a99fa929731a12382ba5431621c81ae96d0b5b4f1ef2b02bc2d')
assert details['review_passed']is True and details['blocking_findings']==[] and details['checks_passed']==44
assert details['archive_independently_rehashed']is True and details['archive_independently_decoded']is False
assert details['poll_wrapper_local_timestamps_available']is details['poll_clock_chronology_claimed']is False
for p,h in details['checked_files'].items():raw(p,h)
for n in ['review-metadata.attempt01.py','attempt01-tool-collection.json','attempt01-correction.json','attempt02-tool-collection.json','resume-review.py','resume-attempt01-tool-collection.json','resume-attempt02-tool-collection.json','seal-review.py']:raw(H/n)
source_peer=doc(C/'persistent-string-promotion-generation5-preservation-independent-source-review-v1.json','d532badfee131b3280bd8dbdd79f2932f439c3c0ac375bb3b35bac9761e0b5ee')
assert source_peer['source_review_passed']is True and source_peer['blocking_findings']==[] and source_peer['independent_checks']==111
candidate=doc(C/'persistent-string-promotion-generation5-preservation-source-candidate-v1.json','f87ef53c937356184ff2bf834ba27229dd14df3aa27d6473e74533943d52cc01')
canonical=R/'rocq/AguaLArenaPoolCopy0.v';assert str(canonical)not in checked
archive=D/'whole-failed-generation.tar.gz';assert checked[str(archive)]=='6080e94cbed49f297ad236c1c3b8fe49aa0fcde57b237719e545982d04d9059c'
stamp=datetime.datetime.now(datetime.timezone.utc).isoformat()
manifest=put(H/'manifest.json',{'schema':'promotion_generation5_preservation_independent_actual_manifest_v1','recorded_utc':stamp,'checked_files':dict(checked),'scope_details':ref(H/'resume-review-details.json'),'original_metadata_checks_rerun':44,'resume_checks_passed':44,'historical_terminal_checks_inspected':24,'raw_archive_SHA_independently_rechecked':True,'archive_payload_independently_decoded':False,'original_runtime_input_map_dereferenced':False,'per_poll_local_timestamp_metadata_available':False,'per_poll_clock_chronology_claimed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=put(H/'freeze.json',{'schema':'promotion_generation5_preservation_independent_actual_freeze_v1','recorded_utc':stamp,'manifest':manifest,'scope_details':ref(H/'resume-review-details.json'),'scope':'Root18a9 and exact worker19e8 successful actual64642 bind whole archive readback. Peer independently rechecked finite metadata/resources/inventories/raw archive SHA and exact untimed three-call terminal; no independent archive decode, live process scan or original input payload-map read. Original missing-timestamp refusal and local source-check failure are preserved.','proof_acceptance':False,'full_port_complete':False})
report={'schema':'persistent_string_promotion_later_failure_preservation_review_v7','reviewer':'gen5_actual_peer_resume','recorded_utc':stamp,'failed_collection':ref(E/'persistent-string-promotion-gate-materialization-root-launch-v5/guard-tool-terminal-collection.json'),'whole_generation_manifest':ref(D/'archive-manifest.json'),'preservation_collections':[ref(A/'tool-terminal-collection.json')],'checked_files':dict(checked),'whole_generation_preserved':True,'originals_unchanged':True,'usable_as_origin':False,'blocking_findings':[],'proof_acceptance':False,'full_port_complete':False}
assert len(report)==13 and str(canonical)not in report['checked_files']
out=put(C/'persistent-string-promotion-generation5-preservation-independent-actual-review-v1.json',report)
print(json.dumps({'review':out,'manifest':manifest,'freeze':freeze,'details':ref(H/'resume-review-details.json'),'exact_review_field_count':13,'checked_file_count':len(report['checked_files']),'raw_archive_rehashed':True,'archive_decoded':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
