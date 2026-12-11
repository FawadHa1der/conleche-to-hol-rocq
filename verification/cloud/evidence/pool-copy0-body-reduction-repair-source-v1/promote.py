"""Promote the reviewed proof-body change only after pushed whole-failure preservation."""
import datetime,fcntl,hashlib,json,subprocess,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'pool-copy0-body-reduction-repair-source-v1'
OLD='31b28fa5d3ce18ed663188c376c601727b74afc568075b0997d8c0092a0dc280';NEW='51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d'
def raw(p,h):
 b=Path(p).read_bytes();assert hashlib.sha256(b).hexdigest()==h,str(p);return b
def doc(p,h):return json.loads(raw(p,h))
def ref(p,h):return {'path':str(p),'sha256':h}
assert len(sys.argv)==3
disposition_sha,commit=sys.argv[1:];assert len(commit)==40
disposition_path=C/'persistent-string-promotion-generation5-failure-preservation-root-disposition-v1.json';d=doc(disposition_path,disposition_sha)
assert d['schema']=='persistent_string_promotion_later_failure_preservation_v7' and d['issuer']=='root' and d['failed_session']==73700
assert d['whole_generation_preserved']is d['originals_unchanged']is True and d['preserved_by_sessions']==[64642]
assert d['usable_as_origin']is d['proof_acceptance']is d['full_port_complete']is False
rootpath=C/'persistent-string-promotion-generation5-preservation-root-actual-review-v1.json';rootsha='18a9ef78f4c95c2309fe497183f7ad9913741c2ed3fa8c9ffe244917e9dc2996';root=doc(rootpath,rootsha)
manifest=doc(d['whole_generation_manifest']['path'],d['whole_generation_manifest']['sha256']);raw(manifest['archive']['path'],manifest['archive']['sha256'])
assert manifest['whole_generation_preserved']is True and root['whole_failed_generation_preserved']is True
peer=doc(d['independent_review']['path'],d['independent_review']['sha256']);assert peer['blocking_findings']==[] and peer['whole_generation_preserved']is True
reviewpath=H/'root-source-review.json';reviewsha='1600534bed806d9cba0f1dfdc2173edaeb6e72040faa4b1b6e9fb0d3f190b331';review=doc(reviewpath,reviewsha)
assert review['source_review_passed']is True and review['all_statements_definitions_imports_and_other_proofs_unchanged']is True
for p,h in review['checked_files'].items():raw(p,h)
before=H/'before/AguaLArenaPoolCopy0.v';after=H/'after/AguaLArenaPoolCopy0.v';canonical=R/'rocq/AguaLArenaPoolCopy0.v';failed=Path('/workspace/.proof-native/linux-persistent-string-promotion-v5/AguaLArenaPoolCopy0.v')
raw(before,OLD);candidate=raw(after,NEW);raw(canonical,OLD);raw(failed,OLD)
plan=doc(C/'persistent-string-promotion-linux-dependencies-v6.json','6af111ba39961a98a347bcfaa86c7795d48ab4f3cbacdf95f9dd3e2e73d1b1f9')
pins=doc(C/'persistent-string-promotion-linux-source-pins-v6.json','91599ccf9b8d00652b937ea8dbd6ff0812f7c57da22f9dda2b896d40922518d6')
assert len(plan['modules'])==len(pins)==694 and pins['AguaLArenaPoolCopy0']==NEW
for name,row in plan['modules'].items():
 assert row['sha256']==pins[name];raw(R/row['path'],OLD if name=='AguaLArenaPoolCopy0' else row['sha256'])
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=R,text=True).strip()==commit
remote=subprocess.check_output(['git','ls-remote','origin','refs/heads/complete-upstream-port'],cwd=R,text=True).strip().split()
assert remote==[commit,'refs/heads/complete-upstream-port'],'preservation checkpoint must be pushed'
for p in (disposition_path,Path(manifest['archive']['path'])):
 rel=str(p.relative_to(R));committed=subprocess.check_output(['git','show',commit+':'+rel],cwd=R);assert committed==p.read_bytes(),'exact preservation bytes committed'
recordpath=C/'pool-copy0-body-canonical-source-promotion-v1.json';assert not recordpath.exists()
with Path('/workspace/.proof-linux/proof.lock').open('a')as lock:
 fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
 raw(canonical,OLD);canonical.write_bytes(candidate);raw(canonical,NEW)
 for name,row in plan['modules'].items():raw(R/row['path'],row['sha256'])
 raw(before,OLD);raw(failed,OLD)
 record={'schema':'pool_copy0_body_canonical_source_promotion_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_repair_applied':True,'canonical_source':ref(canonical,NEW),'old_source_sha256':OLD,'retained_before_source':ref(before,OLD),'failed_build_source':ref(failed,OLD),'root_actual_preservation':ref(rootpath,rootsha),'root_failure_preservation':ref(disposition_path,disposition_sha),'root_source_review':ref(reviewpath,reviewsha),'archive_preservation_commit':commit,'archive_preservation_commit_pushed':True,'change_scope':'Only the initial tactic in pool_copy0_body_success: expose exact outer Seq/Call binds and delay continuation reduction. All theorem statements, model definitions, imports and remaining proofs unchanged. Runtime improvement is unconfirmed.','all_694_v6_current_source_pins_match':True,'failed_generation_modified':False,'compiler_executed_for_repaired_source':False,'kernel_audit_performed':False,'proof_acceptance':False,'full_port_complete':False}
 with recordpath.open('x')as f:json.dump(record,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'promotion':ref(recordpath,hashlib.sha256(recordpath.read_bytes()).hexdigest()),'canonical_sha256':NEW,'all694_current_source_pins_match':True,'full_port_complete':False}))
