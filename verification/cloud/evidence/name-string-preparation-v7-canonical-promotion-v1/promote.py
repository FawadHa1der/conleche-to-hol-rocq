"""Promote the independently reviewed one-bracket source after whole failure preservation."""
import datetime,fcntl,hashlib,json,os,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=Path(__file__).parent
OLD='a7debe5c5dd6c16bbbd344cb089bb72ce6bd52c17e6045a00dec6a70964f0f4e'
NEW='ce2fa82a44048cf90fb3a6ce463321bcea5db737f8f5c8d7e570c7a67afae4d7'
TARGET=R/'rocq/AguaLArenaNameStringPromotionPreparation.v'
observations=[]
def raw(p,h=None):
 p=Path(p);assert p.is_absolute()and p.resolve(strict=True)==p
 s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=64*2**20
 b=p.read_bytes();a=p.lstat();assert all(getattr(s,k)==getattr(a,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'))
 digest=hashlib.sha256(b).hexdigest();assert h is None or digest==h,(str(p),digest,h)
 observations.append({'path':str(p),'sha256':digest,'bytes':len(b)});return b
def doc(p,h=None):return json.loads(raw(p,h))
def ref(p):
 p=Path(p);return {'path':str(p),'sha256':hashlib.sha256(raw(p)).hexdigest()}
def save(p,d):
 with p.open('x')as f:json.dump(d,f,indent=2,sort_keys=True);f.write('\n');f.flush();os.fsync(f.fileno())
assert len(sys.argv)==2
with Path('/workspace/.proof-linux/proof.lock').open('a')as lock:
 fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
 preservation_path=C/'persistent-string-promotion-generation7-failure-preservation-root-disposition-v1.json'
 preservation=doc(preservation_path,sys.argv[1]);assert preservation['issuer']=='root'and preservation['failed_session']==48634 and preservation['preserved_by_sessions']==[87576]
 assert preservation['whole_generation_preserved']is preservation['originals_unchanged']is True
 assert preservation['usable_as_origin']is preservation['proof_acceptance']is preservation['full_port_complete']is False
 peer=doc(preservation['independent_review']['path'],preservation['independent_review']['sha256']);assert peer['blocking_findings']==[]and peer['whole_generation_preserved']is True
 root_actual_path=C/'persistent-string-promotion-generation7-preservation-root-actual-review-v1.json'
 actual=doc(root_actual_path,'95a285b056af9e6e75697e90dc233f6505328175cd26d5f46ea6c40f6aabd7e2')
 assert actual['whole_failed_generation_preserved']is actual['archive_digest_rechecked']is actual['full_actual_dispatch_start_all_polls_terminal_verified']is True
 manifest=doc(preservation['whole_generation_manifest']['path'],preservation['whole_generation_manifest']['sha256'])
 assert manifest['archive']==actual['archive']and manifest['source_before_sha256']==OLD
 source_review_path=C/'name-string-preparation-v7-syntax-root-source-review-v1.json'
 source_review=doc(source_review_path,'81d3d0c9744f7a9552b28fcdeb18e76d31305348bde712dfb2342de753ac16c8')
 assert source_review['source_review_passed']is source_review['every_other_byte_unchanged']is source_review['exact_one_closing_bracket_inserted']is True
 assert source_review['blocking_findings']==[]and source_review['compiler_checked']is False
 for p,h in source_review['checked_files'].items():raw(p,h)
 source_peer=doc(source_review['independent_review']['path'],source_review['independent_review']['sha256']);assert source_peer['source_only_review_passed']is True
 candidate_path=E/'name-string-preparation-v7-syntax-candidate-v1/AguaLArenaNameStringPromotionPreparation.v'
 candidate=raw(candidate_path,NEW);before=raw(TARGET,OLD);assert len(candidate)==7415 and len(before)==7414 and candidate==before[:6334]+b']'+before[6334:]
 retained_path=E/'name-string-preparation-v7-syntax-candidate-v1/before.v';raw(retained_path,OLD)
 failed_path=Path('/workspace/.proof-native/linux-persistent-string-promotion-v7/AguaLArenaNameStringPromotionPreparation.v');raw(failed_path,OLD)
 v8peer_path=E/'persistent-string-promotion-launch-source-v8/independent-review-v1/review.json'
 v8peer=doc(v8peer_path,'83af3b46a912dc476c7beeca1dd9889fb62a9e7fafff60f76a0e3ade97e25fbd');assert v8peer['source_review_passed']is True and v8peer['blocking_findings']==[]
 assert v8peer['source_modules']==694 and v8peer['import_edges']==6675 and v8peer['expected_reuse']==577 and v8peer['expected_fresh']==117
 for p,h in v8peer['checked_files'].items():raw(p,h)
 plan_path=C/'persistent-string-promotion-linux-dependencies-v8.json';plan=doc(plan_path,'33f59918d404e1f7e109fffd38c01be631e65ec4b442a7c4f1322dd3d1a7377a')
 pins_path=C/'persistent-string-promotion-linux-source-pins-v8.json';pins=doc(pins_path,'5163d2db450ef8d77626bb764895efe8a1e6ead579380745b2cbda62808da383')
 oldpins=doc(C/'persistent-string-promotion-linux-source-pins-v7.json','fef512b242b9237cd8b8f9dc079d0df294677ba1ac0a4a63c19b55190d24ea1c')
 assert len(pins)==len(plan['modules'])==plan['module_count']==694 and set(pins)==set(plan['modules'])==set(plan['order'])and len(plan['targets'])==8
 assert [k for k in pins if pins[k]!=oldpins[k]]==['AguaLArenaNameStringPromotionPreparation']
 paths={k:(Path(v['path'])if Path(v['path']).is_absolute()else R/v['path'])for k,v in plan['modules'].items()}
 assert len(set(paths.values()))==694 and paths['AguaLArenaNameStringPromotionPreparation']==TARGET
 for k,p in paths.items():assert plan['modules'][k]['sha256']==pins[k];raw(p,oldpins[k])
 # Every condition above completes before the only canonical mutation.
 (O/'canonical-before.v').open('xb').write(before)
 tmp=TARGET.with_name('.AguaLArenaNameStringPromotionPreparation.v8-promotion.tmp');assert not os.path.lexists(tmp)
 with tmp.open('xb')as f:f.write(candidate);f.flush();os.fsync(f.fileno())
 os.chmod(tmp,stat.S_IMODE(TARGET.stat().st_mode));raw(TARGET,OLD);os.replace(tmp,TARGET)
 fd=os.open(TARGET.parent,os.O_RDONLY|os.O_DIRECTORY)
 try:os.fsync(fd)
 finally:os.close(fd)
 current={}
 for k,p in paths.items():b=raw(p,pins[k]);current[k]={'path':str(p),'sha256':pins[k],'bytes':len(b)}
 raw(retained_path,OLD);raw(failed_path,OLD);raw(O/'canonical-before.v',OLD);raw(candidate_path,NEW)
 out=C/'name-string-preparation-v7-canonical-source-promotion-v1.json'
 record={'schema':'name_string_preparation_v7_canonical_source_promotion_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'canonical_promotion_executed':True,'canonical_source':ref(TARGET),'candidate_source':ref(candidate_path),'retained_before_source':ref(retained_path),'failed_build_source':ref(failed_path),'root_failure_preservation':ref(preservation_path),'root_actual_preservation':ref(root_actual_path),'independent_actual_preservation':preservation['independent_review'],'root_source_candidate_review':ref(source_review_path),'independent_source_candidate_review':source_review['independent_review'],'v8_independent_source_review':ref(v8peer_path),'v8_plan':ref(plan_path),'v8_pins':ref(pins_path),'exact_one_closing_bracket_inserted':True,'insertion_byte_offset':6334,'every_other_byte_unchanged':True,'shared_lock_held_during_promotion_and_rehash':True,'all_694_v8_current_source_pins_match':True,'physically_checked_current_source_count':len(current),'physically_checked_current_source_bytes':sum(v['bytes']for v in current.values()),'current_sources':current,'retained_and_failed_sources_unchanged':True,'candidate_compiled':False,'recursive_kernel_audit_performed':False,'whole694_endpoint_accepted':False,'compiler_launch_authorized':False,'current_absence_observed':False,'failed_objects_reusable':False,'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False}
 raw(Path(__file__).resolve());save(O/'physical-read-observations.json',{'observations':observations,'source_promotion_only':True,'proof_acceptance':False,'full_port_complete':False});save(out,record)
 print(json.dumps({'promotion':ref(out),'current_source_count':len(current),'current_source_bytes':record['physically_checked_current_source_bytes'],'candidate_compiled':False,'proof_acceptance':False,'full_port_complete':False}))
