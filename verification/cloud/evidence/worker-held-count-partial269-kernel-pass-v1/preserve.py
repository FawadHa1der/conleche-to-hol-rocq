#!/usr/bin/env python3
from pathlib import Path
import hashlib,json,os,stat,tarfile,datetime
ROOT=Path('/workspace/conleche-to-hol-rocq');CLOUD=ROOT/'verification/cloud'
BUILD=Path('/workspace/.proof-native/worker-held-count-partial269-v1')
OUT=CLOUD/'evidence/worker-held-count-partial269-kernel-pass-v1'
CERT='6f76e7cf89c9b267157ff9d9119d181968ef3a2856c1e745004a4fae4ab676a2'
def sha(p):
 with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def sig(p):
 s=Path(p).lstat();return[s.st_dev,s.st_ino,s.st_mode,s.st_size,s.st_mtime_ns,s.st_ctime_ns]
def inv(root):
 files={};dirs=[]
 for p in sorted(root.rglob('*')):
  mode=p.lstat().st_mode
  if stat.S_ISDIR(mode):dirs.append(str(p.relative_to(root)))
  else:
   assert stat.S_ISREG(mode),str(p)
   before=sig(p);digest=sha(p);assert sig(p)==before
   files[str(p.relative_to(root))]={'sha256':digest,'bytes':p.stat().st_size,'stat':before}
 return files,dirs
def write(name,data):
 p=OUT/name;p.parent.mkdir(parents=True,exist_ok=True)
 with p.open('xb') as f:f.write(data);f.flush();os.fsync(f.fileno())
 return sha(p)
def js(name,row):return write(name,(json.dumps(row,indent=2,sort_keys=True)+'\n').encode())
assert sha(BUILD/'partial-result.json')==CERT
result=json.loads((BUILD/'partial-result.json').read_text());receipt_path=Path(result['kernel_receipt']['receipt'])
assert sha(receipt_path)==result['kernel_receipt']['receipt_sha256']
receipt=json.loads(receipt_path.read_text());assert receipt['status']=='command_passed_not_proof_accepted' and receipt['exit_code']==0
files,dirs=inv(BUILD);info=json.loads((BUILD/'origin-info.json').read_text())
controls={p:h for p,h in receipt['inputs'].items() if not Path(p).is_relative_to(BUILD)}
controls.update(info['identity']['source_provenance']['records'])
for name in ('worker-held-count-phases-failure-v1/archive-review.json','worker-held-count-partial269-preparation-v1/preparation.json','worker-held-count-partial269-preflight-review-v1/review.json'):
 p=CLOUD/'evidence'/name;controls[str(p)]=sha(p)
external={}
for p,digest in controls.items():
 assert sha(p)==digest
 before=sig(p);raw=Path(p).read_bytes();assert sig(p)==before
 destination='controls/'+hashlib.sha256(p.encode()).hexdigest()+'-'+Path(p).name
 assert write(destination,raw)==digest
 external[p]={'snapshot':destination,'sha256':digest,'bytes':len(raw),'stat':before}
logs={}
for label in ('prepare','kernel'):
 p=Path('/workspace/.proof-native/cloud-bootstrap')/('main-partial269-'+label+'-v1.log')
 before=sig(p);raw=p.read_bytes();assert sig(p)==before
 destination='outer-'+label+'.log';digest=write(destination,raw)
 logs[str(p)]={'snapshot':destination,'sha256':digest,'bytes':len(raw),'stat':before}
manifest={'schema':'partial269_kernel_pass_archive_manifest_v1','original_build':str(BUILD),'certificate_sha256':CERT,
 'build_files':files,'build_directories':dirs,'external_controls':external,'outer_logs':logs,
 'coordinator_outer_process_collection':{'prepare_session':20496,'prepare_exit_code':0,'kernel_session':72271,'kernel_exit_code':0},
 'original_failed_build_archive_sha256':'4c1d9c39f2dfac7372e9bdcb9c640e0308ff4107a2270ee20ddb8340f4b7ee38',
 'proof_acceptance':False,'full_port_complete':False}
manifest_sha=js('archive-manifest.json',manifest)
archive=OUT/'actual-partial-kernel-build.tar.gz'
with archive.open('xb') as f:
 with tarfile.open(fileobj=f,mode='w:gz',compresslevel=6) as tar:
  tar.add(BUILD,arcname='build',recursive=False)
  for relative in dirs:tar.add(BUILD/relative,arcname='build/'+relative,recursive=False)
  for relative in files:tar.add(BUILD/relative,arcname='build/'+relative,recursive=False)
  for row in [*external.values(),*logs.values()]:tar.add(OUT/row['snapshot'],arcname=row['snapshot'],recursive=False)
  tar.add(OUT/'archive-manifest.json',arcname='archive-manifest.json',recursive=False)
 f.flush();os.fsync(f.fileno())
expected={'build/'+p:{k:r[k] for k in ('sha256','bytes')} for p,r in files.items()}
expected.update({r['snapshot']:{k:r[k] for k in ('sha256','bytes')} for r in [*external.values(),*logs.values()]})
expected['archive-manifest.json']={'sha256':manifest_sha,'bytes':(OUT/'archive-manifest.json').stat().st_size}
seen=set();seen_dirs=set()
with tarfile.open(archive,'r:gz') as tar:
 for member in tar:
  if member.isdir():seen_dirs.add(member.name);continue
  assert member.isfile() and member.name in expected and member.name not in seen
  assert {'sha256':hashlib.file_digest(tar.extractfile(member),'sha256').hexdigest(),'bytes':member.size}==expected[member.name]
  seen.add(member.name)
assert seen==set(expected) and seen_dirs=={'build',*['build/'+p for p in dirs]}
assert inv(BUILD)==(files,dirs)
for p,row in {**external,**logs}.items():assert sha(p)==row['sha256'] and sig(p)==row['stat']
report={'schema':'partial269_kernel_pass_archive_review_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'status':'complete_partial_build_controls_outerlogs_preserved_tar_readback_original_recheck_passed','archive_sha256':sha(archive),
 'archive_bytes':archive.stat().st_size,'manifest_sha256':manifest_sha,'build_files':len(files),'external_controls':len(external),
 'archive_regular_files_verified':len(seen),'certificate_sha256':CERT,'kernel_receipt_sha256':result['kernel_receipt']['receipt_sha256'],
 'modules':result['source_modules'],'targets':result['targets'],'assumption_categories':result['assumption_categories'],
 'kernel_elapsed_seconds':receipt['elapsed_seconds'],'kernel_sampled_peak_group_rss_bytes':receipt['sampled_peak_group_rss_bytes'],
 'scope':'Preserved separate269 kernel certification only; failed target and full Main1715/1722 correspondence remain unaccepted.',
 'original_source_or_build_modified':False,'compiler_or_kernel_launched_by_preserver':False,'proof_acceptance':False,'full_port_complete':False}
review_sha=js('archive-review.json',report)
for p in OUT.rglob('*'):
 if p.is_file():p.chmod(0o444)
for p in [OUT,*[x for x in OUT.rglob('*') if x.is_dir()]]:
 fd=os.open(p,os.O_RDONLY|os.O_DIRECTORY);os.fsync(fd);os.close(fd)
print(json.dumps({'archive_sha256':report['archive_sha256'],'archive_bytes':report['archive_bytes'],'review_sha256':review_sha,'manifest_sha256':manifest_sha,'build_files':len(files),'status':report['status']},sort_keys=True))
