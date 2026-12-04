#!/usr/bin/env python3
"""Preserve the completed failed attempt without modifying source/build files."""
from pathlib import Path
import datetime,hashlib,json,os,stat,tarfile
ROOT=Path('/workspace/conleche-to-hol-rocq');CLOUD=ROOT/'verification/cloud'
BUILD=Path('/workspace/.proof-native/worker-held-count-phases-linux-fresh-v1')
LOG=Path('/workspace/.proof-native/cloud-bootstrap/main-worker-held-count-phases-v1.log')
OUT=CLOUD/'evidence/worker-held-count-phases-failure-v1'
FAILED=BUILD/'evidence/20261204T014344-4b5c24f277fc4e9d8fccbb25f3796b39/receipt.json'
def sha(p):
 with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def signature(p):
 s=p.lstat();return [s.st_dev,s.st_ino,s.st_mode,s.st_size,s.st_mtime_ns,s.st_ctime_ns]
def inventory(root):
 files={};directories=[]
 for p in sorted(root.rglob('*')):
  s=p.lstat()
  if stat.S_ISDIR(s.st_mode):directories.append(str(p.relative_to(root)))
  else:
   assert stat.S_ISREG(s.st_mode), 'Unexpected nonregular file '+str(p)
   before=signature(p);digest=sha(p);assert signature(p)==before
   files[str(p.relative_to(root))]={'sha256':digest,'bytes':s.st_size,'stat':before}
 return files,directories
def write(name,data):
 p=OUT/name;p.parent.mkdir(parents=True,exist_ok=True)
 with p.open('xb') as f:f.write(data);f.flush();os.fsync(f.fileno())
 return sha(p)
def js(name,row):return write(name,(json.dumps(row,indent=2,sort_keys=True)+'\n').encode())
files,directories=inventory(BUILD)
identity=json.loads((BUILD/'identity.json').read_text());plan=json.loads((BUILD/'source-plan.json').read_text())
launch=CLOUD/'worker-held-count-phases-root-launch-plan-v1.json';launchrow=json.loads(launch.read_text())
controls=[launch,CLOUD/'rocq_fresh.py',CLOUD/'rocq_dependencies.py',CLOUD/'linux_job.py',
 CLOUD/'worker-held-count-phases-linux-dependencies-v1.json',CLOUD/'worker-held-count-phases-linux-source-pins-v1.json',
 CLOUD/'worker-held-count-phases-root-source-review-v1.json',CLOUD/'worker-held-count-phases-independent-source-review-v1.json',
 CLOUD/'worker-held-count-phases-source-review-v1.md',CLOUD/'worker-held-count-phases-source-preparation-v1.json',
 CLOUD/'worker-held-count-phases-fresh-provenance-preflight-v1.json',
 *[Path(p) for p in identity['source_provenance']['records']],
 *[ROOT/plan['modules'][name]['path'] for name in plan['targets']]]
controls=list(dict.fromkeys(controls));control_manifest={}
for p in controls:
 before=signature(p);raw=p.read_bytes();digest=hashlib.sha256(raw).hexdigest();assert signature(p)==before
 target='controls/'+str(p.relative_to(ROOT));write(target,raw)
 control_manifest[str(p)]={'snapshot':target,'sha256':digest,'bytes':len(raw),'stat':before}
assert sha(CLOUD/'rocq_fresh.py')==identity['driver_sha256']==launchrow['driver_sha256']
assert sha(CLOUD/'rocq_dependencies.py')==identity['dependency_helper_sha256']
assert sha(CLOUD/'linux_job.py')==identity['runner_sha256']
assert sha(CLOUD/'worker-held-count-phases-linux-dependencies-v1.json')==identity['plan_sha256']==launchrow['plan_sha256']
assert sha(CLOUD/'worker-held-count-phases-linux-source-pins-v1.json')==launchrow['source_pins_sha256']
for name in plan['targets']:
 assert sha(ROOT/plan['modules'][name]['path'])==plan['modules'][name]['sha256']==sha(BUILD/(name+'.v'))
log_stat=signature(LOG);log_bytes=LOG.read_bytes();assert signature(LOG)==log_stat
log_sha=write('outer-driver.log',log_bytes)
manifest={'schema':'failed_fresh_build_archive_manifest_v1','original_build':str(BUILD),'files':files,'directories':directories,
 'controls':control_manifest,'outer_log':{'path':str(LOG),'sha256':log_sha,'bytes':len(log_bytes),'stat':log_stat},
 'outer_execution_from_coordinator':{'session_id':80834,'collected_exit_code':1,'finished_utc':'2026-12-04T01:43:52.616216+00:00'},
 'proof_acceptance':False,'full_port_complete':False}
manifest_sha=js('archive-manifest.json',manifest)
archive=OUT/'actual-failed-build.tar.gz'
with archive.open('xb') as f:
 with tarfile.open(fileobj=f,mode='w:gz',compresslevel=6) as tar:
  tar.add(BUILD,arcname='build',recursive=False)
  for relative in directories:tar.add(BUILD/relative,arcname='build/'+relative,recursive=False)
  for relative in files:tar.add(BUILD/relative,arcname='build/'+relative,recursive=False)
  tar.add(OUT/'outer-driver.log',arcname='outer-driver.log',recursive=False)
  for row in control_manifest.values():tar.add(OUT/row['snapshot'],arcname=row['snapshot'],recursive=False)
  tar.add(OUT/'archive-manifest.json',arcname='archive-manifest.json',recursive=False)
 f.flush();os.fsync(f.fileno())
expected={'build/'+p:{'sha256':r['sha256'],'bytes':r['bytes']} for p,r in files.items()}
expected.update({r['snapshot']:{'sha256':r['sha256'],'bytes':r['bytes']} for r in control_manifest.values()})
expected['outer-driver.log']={'sha256':log_sha,'bytes':len(log_bytes)}
expected['archive-manifest.json']={'sha256':manifest_sha,'bytes':(OUT/'archive-manifest.json').stat().st_size}
seen=set();seen_dirs=set()
with tarfile.open(archive,'r:gz') as tar:
 for member in tar:
  if member.isdir():seen_dirs.add(member.name);continue
  assert member.isfile() and member.name in expected and member.name not in seen
  stream=tar.extractfile(member);digest=hashlib.file_digest(stream,'sha256').hexdigest()
  assert {'sha256':digest,'bytes':member.size}==expected[member.name],member.name
  seen.add(member.name)
assert seen==set(expected)
assert seen_dirs=={'build',*['build/'+p for p in directories]}
assert inventory(BUILD)==(files,directories),'Build changed during preservation'
assert sha(LOG)==log_sha and signature(LOG)==log_stat
for p,row in control_manifest.items():assert sha(p)==row['sha256'] and signature(Path(p))==row['stat']
failed=json.loads(FAILED.read_text());markers=list((BUILD/'compiled').glob('*.json'));results=list(BUILD.glob('kernel-result*'))
assert len(markers)==269 and not results and failed['status']=='command_failed' and failed['exit_code']==1
report={'schema':'failed_fresh_build_archive_review_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'status':'complete_failed_tree_controls_log_preserved_tar_readback_and_original_recheck_passed','original_build':str(BUILD),
 'archive_sha256':sha(archive),'archive_bytes':archive.stat().st_size,'manifest_sha256':manifest_sha,
 'build_files':len(files),'build_bytes':sum(r['bytes'] for r in files.values()),'control_files':len(control_manifest),
 'archive_regular_files_checked':len(seen),'identity_sha256':sha(BUILD/'identity.json'),'original_source_modules':len(plan['modules']),
 'successful_compile_markers':269,'failed_compile_ordinal':270,'failed_module':'SourceSchedulerQueueActorHeldReadPhases',
 'failed_receipt_sha256':sha(FAILED),'failed_child_exit_code':1,'failed_child_finished_utc':failed['finished_utc'],
 'failed_child_elapsed_seconds':failed['elapsed_seconds'],'failed_child_sampled_peak_group_rss_bytes':failed['sampled_peak_group_rss_bytes'],
 'outer_execution_from_coordinator':manifest['outer_execution_from_coordinator'],'final_kernel_result_present':False,
 'scope':'Complete failed attempt preservation only; compile-prefix certification and source repair remain separate.',
 'original_build_or_source_modified':False,'compiler_or_kernel_invoked':False,'proof_acceptance':False,'full_port_complete':False}
review_sha=js('archive-review.json',report)
for p in OUT.rglob('*'):
 if p.is_file():p.chmod(0o444)
for p in [OUT,*[x for x in OUT.rglob('*') if x.is_dir()]]:
 fd=os.open(p,os.O_RDONLY|os.O_DIRECTORY);os.fsync(fd);os.close(fd)
print(json.dumps({'archive_sha256':report['archive_sha256'],'archive_bytes':report['archive_bytes'],'manifest_sha256':manifest_sha,
 'review_sha256':review_sha,'identity_sha256':report['identity_sha256'],'build_files':len(files),'controls':len(control_manifest),'status':report['status']},sort_keys=True))
