#!/usr/bin/env python3
import sys
sys.dont_write_bytecode=True
from pathlib import Path
import datetime,hashlib,json,os
from unittest.mock import patch
CLOUD=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
BUILD=Path('/workspace/.proof-native/worker-held-count-partial269-v1')
PREFIX=Path('/workspace/.proof-native/opam/conleche-linux')
PREFLIGHT='7ccfeb7b7416011a8ffae1e222f22d10fe4448f3661e8f9c397fdf41fef46522'
PARTIAL='5172bd4bfc24d8d70fcff0f4a0382ac4424b2a06a602edb71ac5de16b36ab271'
def sha(p):
 with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
assert sha(CLOUD/'rocq_partial.py')==PARTIAL
sys.path.insert(0,str(CLOUD));import rocq_partial as partial
with patch('subprocess.Popen',side_effect=AssertionError('process forbidden')),patch('fcntl.flock',side_effect=AssertionError('lock forbidden')),\
 patch('linux_job.run',side_effect=AssertionError('proof job forbidden')),\
 patch.object(partial,'prepare',side_effect=AssertionError('prepare forbidden')),patch.object(partial,'execute',side_effect=AssertionError('execute forbidden')):
 preflight,info=partial.verify_prepared(BUILD,PREFLIGHT,PREFIX)
assert len(info['modules'])==269 and len(info['original_plan']['modules'])==1715
assert preflight['targets']==['SourceSchedulerIdleMutexFacts','SourceSchedulerQueueActorIdleRead']
assert info['identity_sha256']=='a5e66dff206a37400945f7024e7cba2a24fd115ee1a4fe3d3042a059f42881f6'
assert not (BUILD/'partial-result.json').exists() and not (BUILD/'evidence').exists()
assert sha(CLOUD/'rocq_partial.py')==PARTIAL and sha(BUILD/'preflight.json')==PREFLIGHT
row={'schema':'main_partial269_independent_preflight_review_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'status':'prepared_copy_source_lineage_verified_no_kernel_result','build':str(BUILD),'preflight_sha256':PREFLIGHT,
 'partial_helper_sha256':PARTIAL,'original_identity_sha256':info['identity_sha256'],'modules':269,'original_plan_modules':1715,
 'frontier_targets':preflight['targets'],'controls_sha256':{n:sha(BUILD/n) for n in ('preflight.json','origin-info.json','source-plan.json','origin-index.json','copy-manifest.json')},
 'scope':'Frozen verify_prepared reconstructed original full source/dependency/tool/receipt contract and checked all269 copied sources/objects/copy receipts/metadata snapshots. This is not a kernel-passed certificate.',
 'failed_target_excluded':'SourceSchedulerQueueActorHeldReadPhases','kernel_executed_by_reviewer':False,'proof_job_or_lock_used':False,
 'kernel_result_available':False,'may_reuse_as_kernel_passed_origin':False,'future_kernel_budget':{'rss_gib':16,'seconds':3600,'reserve_gib':7,'admission_gib':23},
 'proof_acceptance':False,'full_port_complete':False}
p=CLOUD/'evidence/worker-held-count-partial269-preflight-review-v1/review.json'
with p.open('x') as f:json.dump(row,f,indent=2,sort_keys=True);f.write('\n');f.flush();os.fsync(f.fileno())
p.chmod(0o444);fd=os.open(p.parent,os.O_RDONLY|os.O_DIRECTORY);os.fsync(fd);os.close(fd)
print(json.dumps({'status':row['status'],'review_sha256':sha(p),'preflight_sha256':PREFLIGHT,'modules':269}))
