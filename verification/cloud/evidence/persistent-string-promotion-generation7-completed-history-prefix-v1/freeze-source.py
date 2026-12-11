"""Seal unchanged thirteen-job author metadata after independent review; no runtime."""
import datetime,hashlib,json,os,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=Path(__file__).parent;O=E/'persistent-string-promotion-generation7-completed-history-prefix-independent-v1'
F={'execution_authorization':False,'compiler_launch_authorized':False,'root_history_issued':False,'complete_for_future_admission':False,'current_process_absence_observed':False,'archive_payload_read_or_decoded':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
def raw(p,d=None):
 p=Path(p);a=p.lstat();assert p.is_relative_to(C)and p.resolve()==p and stat.S_ISREG(a.st_mode)and a.st_nlink==1 and a.st_size<=16*2**20
 with p.open('rb')as f:
  q=os.fstat(f.fileno());assert(a.st_dev,a.st_ino,a.st_size,a.st_mtime_ns,a.st_ctime_ns)==(q.st_dev,q.st_ino,q.st_size,q.st_mtime_ns,q.st_ctime_ns);b=f.read(16*2**20+1)
 z=p.lstat();assert(a.st_dev,a.st_ino,a.st_size,a.st_mtime_ns,a.st_ctime_ns)==(z.st_dev,z.st_ino,z.st_size,z.st_mtime_ns,z.st_ctime_ns)and len(b)==a.st_size
 h=hashlib.sha256(b).hexdigest();assert d is None or h==d;return b,h
def ref(p,d=None):return{'path':str(p),'sha256':raw(p,d)[1]}
def doc(p,d=None):return json.loads(raw(p,d)[0])
def save(n,v):
 b=(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();assert len(b)<=16*2**20
 with(H/n).open('xb')as f:f.write(b);f.flush();os.fsync(f.fileno())
 return ref(H/n)
def merge(m,p,d):assert p not in m or m[p]==d;m[p]=d
for n in('manifest.json','freeze.json','freeze-tool-return.json'):assert not(H/n).exists()
expected={'assemble-history-v3.py':'c4414361ffe1bbd6bd2663227e97497d38b52da1d12e7309b7646e9240374f09','history.json':'ca3a3e78aeed9f9671a38960ca34c1e8c4f5455c1eb7a43d1dfe0dde36fc32e5','vectors.json':'4bd2207bab32d35e28e47b6a5f96233cf98148705deeaf7a2a6f6fb4d7055525','partial-admission-status.json':'a09557ab1491be8109bddd6e02db73a66fba39f2241800faa73a78a2a1b943e5','context.json':'96268c327b77672ab36132c2e6d60b41a2c96ed8c1ec42b8b68c403c711d5a30','derivation-report.json':'1e250a8fec7821bc1831278ffb57add5af97c29195410123834b5f70d2f6199d'}
refs={n:ref(H/n,h)for n,h in expected.items()}
peer_ref=ref(O/'review.json','9b1a2ed6aade500ad5a46aa82bfe1a371df6b1fb1f3dae68f9196ecc60d2240c');pm_ref=ref(O/'manifest.json','567eed105b1ae76651c04ee468bf67081b5d058e4cd2a995c3b8a07a63b2d150');pf_ref=ref(O/'freeze.json','3b0667d0d85aec1628dc8b9ffa19df3d5811ba32b321df73ec5966c61a4cd9f9');pt_ref=ref(O/'freeze-tool-return.json','843e611d860225d8fb064900afb10848a389b8377812267f4faec47812bec591')
peer=doc(peer_ref['path'],peer_ref['sha256']);pm=doc(pm_ref['path'],pm_ref['sha256']);pf=doc(pf_ref['path'],pf_ref['sha256'])
assert peer['schema']=='persistent_string_promotion_generation7_completed_history_prefix_independent_review_v1'and peer['source_metadata_review_passed']is True and peer['blocking_findings']==[]and peer['check_count']==1399
assert peer['old11_jobs_unchanged']is peer['failed_job_only_preservation_changed']is peer['exact87576_all_token_command_encoding_verified']is True
assert(peer['leader_count'],peer['control_count'],peer['listed_receipt_count'],peer['earlier_baseline_leader_count'])==(704,68,470,234)
for name,key in [('history.json','history'),('vectors.json','vectors'),('partial-admission-status.json','mandatory_status'),('context.json','context'),('assemble-history-v3.py','assembler')]:assert peer[key]==refs[name]
assert pf['manifest']==pm_ref and pf['review']==peer_ref and pf['source_metadata_review_passed']is True
for k in('execution_authorization','proof_acceptance','full_port_complete','complete_for_future_admission','root_history_issued','current_absence_observed'):assert peer[k]is False
history=doc(H/'history.json',expected['history.json']);vectors=doc(H/'vectors.json',expected['vectors.json']);status=doc(H/'partial-admission-status.json',expected['partial-admission-status.json'])
assert history['issuer']=='source_candidate'and history['all_jobs_since_disposition_listed']is False and len(history['jobs'])==13 and history['jobs'][3]['session_id']is None
assert history['jobs'][11]['session_id']==48634 and history['jobs'][11]['preservation']['sha256']=='792d7bbcaca3536377628d7caf4ca5400697560f35e1760e07b6c143d08511da'and history['jobs'][12]['session_id']==87576
assert len(vectors['leaders'])==704 and len(vectors['required_absent_pids'])==68 and status['complete_for_future_admission']is status['root_history_issued']is status['runtime_history_validator_must_accept']is False
actual=doc(H/'generation-tool-return.json','efe7aea61ff540af6a823119affe4b2f92fa1081336f9bc001926829b2dad9aa');assert actual['chunk_id']=='11dfc4'and type(actual['exit_code'])is int and actual['exit_code']==0
files=dict(pm['files']);assert len(files)==pm['file_count']==166
future={str(H/n)for n in('manifest.json','freeze.json','freeze-tool-return.json')}
assert not(future&set(files))and not(future&set(peer['checked_files'])) # no peer/author hash cycle
for p,d in peer['checked_files'].items():assert files.get(p)==d
for p,d in doc(H/'derivation-report.json',expected['derivation-report.json'])['checked_source_and_retained_metadata'].items():merge(files,p,d)
for folder in(H,O):
 for p in sorted(folder.iterdir()):
  assert p.is_file()and not p.is_symlink();r=ref(p);merge(files,r['path'],r['sha256'])
sizes={}
for p,d in files.items():b,_=raw(p,d);sizes[p]=len(b)
for n,h in expected.items():assert files[str(H/n)]==h
manifest=save('manifest.json',{'schema':'persistent_string_promotion_generation7_completed_history_prefix_source_manifest_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'files':dict(sorted(files.items())),'file_sizes':dict(sorted(sizes.items())),'file_count':len(files),'total_bytes':sum(sizes.values()),'source':refs['assemble-history-v3.py'],'history':refs['history.json'],'vectors':refs['vectors.json'],'mandatory_status':refs['partial-admission-status.json'],'context':refs['context.json'],'independent_review':peer_ref,'independent_manifest':pm_ref,'independent_freeze':pf_ref,'independent_freeze_tool_return':pt_ref,'independent_checks_passed':1399,'source_metadata_review_passed':True,'original_emitted_outputs_unchanged':True,'failed_attempt_and_additive_correction_preserved':True,'pending_acceptance_snapshot_retained_as_historical_scaffold':True,'no_peer_author_manifest_hash_cycle':True,**F})
freeze=save('freeze.json',{'schema':'persistent_string_promotion_generation7_completed_history_prefix_source_freeze_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'manifest':manifest,'history':refs['history.json'],'vectors':refs['vectors.json'],'mandatory_status':refs['partial-admission-status.json'],'context':refs['context.json'],'independent_review':peer_ref,'independent_checks_passed':1399,'source_metadata_review_passed':True,'job_count':13,'leader_count':704,'control_count':68,'old11_jobs_unchanged':True,'failed48634_only_preservation_changed':True,'actual87576_only_new_job':True,**F})
print(json.dumps({'manifest':manifest,'freeze':freeze,'source':refs['assemble-history-v3.py'],'history':refs['history.json'],'vectors':refs['vectors.json'],'mandatory_status':refs['partial-admission-status.json'],'context':refs['context.json'],'independent_review':peer_ref,'finite_files':len(files),'total_bytes':sum(sizes.values()),'job_count':13,'leader_count':704,'control_count':68,**F},sort_keys=True))
