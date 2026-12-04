#!/usr/bin/env python3
"""Read-only frozen compiled-prefix verification; never prepare/execute a job."""
import sys
sys.dont_write_bytecode=True
from pathlib import Path
import datetime,hashlib,json,os
from unittest.mock import patch
ROOT=Path('/workspace/conleche-to-hol-rocq');CLOUD=ROOT/'verification/cloud'
OUT=CLOUD/'evidence/worker-held-count-partial269-preparation-v1'
BUILD=Path('/workspace/.proof-native/worker-held-count-phases-linux-fresh-v1')
PREFIX=Path('/workspace/.proof-native/opam/conleche-linux')
FUTURE=Path('/workspace/.proof-native/worker-held-count-partial269-v1')
IDENTITY='a5e66dff206a37400945f7024e7cba2a24fd115ee1a4fe3d3042a059f42881f6'
PINS={'rocq_partial.py':'5172bd4bfc24d8d70fcff0f4a0382ac4424b2a06a602edb71ac5de16b36ab271',
 'rocq_extend.py':'d68c6f2a844f83e35fccb12ae2877a0035f6c9ec4de7c3344fe8f9a3676b5aaa',
 'rocq_fresh.py':'b640fdbc3a6027ef85de1561dd918f8cf225321e6c39f4fd38bc48d046ce826f',
 'rocq_dependencies.py':'e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c',
 'linux_job.py':'d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'}
def sha(p):
 with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def put(name,row):
 p=OUT/name
 with p.open('x') as f:json.dump(row,f,indent=2,sort_keys=True);f.write('\n');f.flush();os.fsync(f.fileno())
 p.chmod(0o444);return sha(p)
for n,h in PINS.items():assert sha(CLOUD/n)==h
assert sha(BUILD/'identity.json')==IDENTITY and not FUTURE.exists()
sys.path.insert(0,str(CLOUD))
import rocq_partial as partial
with patch('subprocess.Popen',side_effect=AssertionError('process forbidden')), patch('fcntl.flock',side_effect=AssertionError('lock forbidden')), \
     patch('linux_job.run',side_effect=AssertionError('proof job forbidden')), \
     patch.object(partial,'prepare',side_effect=AssertionError('prepare not authorized')), \
     patch.object(partial,'execute',side_effect=AssertionError('execute not authorized')):
 info=partial.verify_compiled_prefix(BUILD,IDENTITY,PREFIX)
assert len(info['modules'])==269 and len(info['original_plan']['modules'])==1715
assert info['subset_plan']['targets']==['SourceSchedulerIdleMutexFacts','SourceSchedulerQueueActorIdleRead']
assert 'SourceSchedulerQueueActorHeldReadPhases' not in info['modules']
assert not list(BUILD.glob('kernel-result*'))
assert partial.ext.fresh.libraries(PREFIX)==info['identity']['library_sha256']
assert sha(BUILD/'identity.json')==IDENTITY
for n,h in PINS.items():assert sha(CLOUD/n)==h
verified_sha=put('verified-prefix-info.json',info)
receipts=[json.loads(Path(row['compile_receipt']['receipt']).read_text()) for row in info['modules'].values()]
compile_time=sum(r['elapsed_seconds'] for r in receipts);peak=max(r['sampled_peak_group_rss_bytes'] for r in receipts)
objects=sum((BUILD/(n+'.vo')).stat().st_size for n in info['modules'])
prepare=['python3','-B',str(CLOUD/'rocq_partial.py'),'prepare','--origin-build',str(BUILD),'--origin-identity-sha256',IDENTITY,
 '--prefix',str(PREFIX),'--build',str(FUTURE),'--expected-module-count','269']
execute=['python3','-B',str(CLOUD/'rocq_partial.py'),'execute','--build',str(FUTURE),'--prefix',str(PREFIX),
 '--preflight-sha256','<REQUIRED_SHA256_OF_FUTURE_PREPARED_PREFLIGHT_JSON>','--audit-seconds','3600','--audit-rss-gib','16','--reserve-gib','7']
report={'schema':'main_compiled_prefix_partial_certification_preparation_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'status':'compiled_prefix_strictly_verified_read_only_kernel_certification_not_executed','original_build':str(BUILD),
 'original_identity_sha256':IDENTITY,'frozen_helpers':PINS,'verified_prefix_info_sha256':verified_sha,
 'original_source_modules':1715,'verified_successful_compile_modules':269,'dependency_closed':True,
 'kernel_frontier_targets':info['subset_plan']['targets'],'failed_module_excluded':'SourceSchedulerQueueActorHeldReadPhases',
 'metadata_files_verified':len(info['metadata']),'artifact_files_verified':len(info['artifacts']),
 'toolchain_inventory_entries':len(info['identity']['library_sha256']),'retained_object_bytes':objects,
 'retained_compile_elapsed_seconds_sum':compile_time,'retained_compile_max_sampled_peak_rss_bytes':peak,
 'proposed_prepare_argv':prepare,'proposed_execute_argv_template':execute,
 'proposed_kernel_budget':{'rss_gib':16,'timeout_seconds':3600,'reserve_gib':7,'minimum_admission_headroom_gib':23,
 'basis':'Preserve reviewed Main kernel budget; historical Main peak11.9GiB is not evidence that this269 subset will fit a smaller cap.'},
 'prepare_executed':False,'kernel_executed':False,'reusable_certificate_available':False,
 'next_gates':['Root reserves serial slot and checks actual headroom/disk.','Run frozen prepare into a new directory, independently review resulting preflight SHA.','Run separate recursive kernel on exact two-target269 closure under16/3600/7.','Strictly verify passed certificate before any extension reuses objects.'],
 'scope':'Read-only successful compile-prefix/provenance verification and prospective command budget only. No kernel result, repaired target acceptance, or full1715 acceptance.',
 'compiler_or_kernel_invoked':False,'original_build_or_source_modified':False,'proof_acceptance':False,'full_port_complete':False}
h=put('preparation.json',report)
fd=os.open(OUT,os.O_RDONLY|os.O_DIRECTORY);os.fsync(fd);os.close(fd)
print(json.dumps({'report_sha256':h,'info_sha256':verified_sha,'modules':269,'frontier':report['kernel_frontier_targets'],
 'compile_elapsed_seconds_saved_if_certified':compile_time,'retained_objects_bytes':objects,'status':report['status']},sort_keys=True))
