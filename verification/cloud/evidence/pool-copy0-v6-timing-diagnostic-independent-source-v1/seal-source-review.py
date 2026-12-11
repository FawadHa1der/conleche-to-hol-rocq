#!/usr/bin/env python3
import datetime,hashlib,json,pathlib,stat
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=E/'pool-copy0-v6-timing-diagnostic-independent-source-v1'
OUT=C/'pool-copy0-v6-timing-diagnostic-independent-source-review-v1.json';checked={};sizes={}
def add(p,h=None):
 p=pathlib.Path(p);s=p.lstat();assert p.is_relative_to(C)and p.resolve(strict=True)==p and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*1024**2
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or h==d;checked[str(p)]=d;sizes[str(p)]=len(b);return b
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def save(p,j):p.open('xb').write((json.dumps(j,sort_keys=True,indent=2)+'\n').encode());add(p)
copy=json.loads(add(O/'copy-source-checks.json','c9d7b39b04483747242d1a97e79dd8bb5349808ec08ef2d3ae48698893d1875c'))
proposal=json.loads(add(O/'proposal-checks.json','839f785cf1ebccb303cb2e42bafdacc3b82ddad974fb8de17755723637b5ebc6'))
assert copy['checks_passed']==201 and proposal['checks_passed']==84
for result in (copy,proposal):
 for p,h in result['checked_files'].items():add(p,h)
for p in sorted(O.iterdir()):
 if p.is_file():add(p)
add(E/'pool-copy0-v6-timing-diagnostic-independent-proposal-freeze-tool-return-v1.json')
for name,chunk in [('proposal-review-tool-return.json','7247f0'),('copy-source-review-tool-return.json','e71906')]:
 j=json.loads(add(O/name));assert j['tool']=='exec_command'and j['tool_result']['chunk_id']==chunk and j['tool_result']['exit_code']==0
no={k:False for k in ('execution_authorization','compiler_launch_authorized','actual_copy_created','compiler_or_runner_executed','kernel_audit_performed','current_process_absence_observed','proof_acceptance','full_port_complete','usable_as_origin')}
review={'schema':'pool_copy0_v6_timing_diagnostic_independent_source_review_v1','issuer':'independent','reviewer':'gen5_actual_peer_resume','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],'source':copy['copy_source'],'proposal':proposal['proposal'],'copy_source_manifest':copy['copy_source_manifest'],'copy_source_freeze':copy['copy_source_freeze'],'existing_runner':{'path':str(C/'linux_job.py'),'sha256':checked[str(C/'linux_job.py')]},'checked_files':dict(sorted(checked.items())),'independent_checks_passed':285,'proposal_checks_passed':84,'copy_checks_passed':201,'author_copy_checks_authenticated_not_rerun':82,'proposal_checks':ref(O/'proposal-checks.json'),'copy_checks':ref(O/'copy-source-checks.json'),'exact_proposal_tool_return':ref(O/'proposal-review-tool-return.json'),'exact_copy_tool_return':ref(O/'copy-source-review-tool-return.json'),
 'findings':['The sole compiler argv change is -time; unchanged linux_job CLI preserves300 seconds,4GiB RSS,7GiB reserve,0.1-second sampling and shared exclusive proof lock.','The exact pinned V6 plan yields586 transitive object names plus unchanged source5167. Runner receives588 inputs including the eventual copied-input manifest and one targetVO output.','Copy helper requires six concrete accepted-preservation descriptors at fixed G6 paths, closed13-field root/peer envelopes, exact failed70628 collection, peer/rootactual/manifest/inventory joins, full actual terminal assertion, equal accepted before/after inventories and primitive status/identity fields.','Copy helper preserves the source and failed generation; every copied file must match accepted archive inventory identity, byte size and digest, with nofollow/exclusive opens, output fsync, final source and destination identity/digest checks and exclusive manifest. It starts no compiler or supervisor.','Pending acceptance descriptors reject before native file access or directory creation. All target compiled/auxiliary outputs are excluded from initial copy.','Existing runner records observed hashes rather than enforcing preselected hashes, so the root handoff must authenticate the final587 copied inputs and input manifest before dispatch. All incidental outputs remain diagnostic evidence only.'],
 'remaining_runtime_obligations':copy['remaining_runtime_obligations'],'actual_preservation_parameters_supplied':False,'scope':'Immutable C source and metadata plus owned in-memory pure fixtures only. No native/payload/binary reads, real filesystem copy, proof process, kernel, supervisor, process scan or production entrypoint was executed. This source clearance is conditional on concrete accepted preservation parameters and does not authorize an actual compiler run.',**no}
save(OUT,review)
manifest={'schema':'pool_copy0_v6_timing_diagnostic_independent_source_manifest_v1','checked_files':dict(sorted(checked.items())),'file_sizes':dict(sorted(sizes.items())),'file_count':len(checked),'total_bytes':sum(sizes.values()),'review':ref(OUT),**no};save(O/'manifest.json',manifest)
freeze={'schema':'pool_copy0_v6_timing_diagnostic_independent_source_freeze_v1','review':ref(OUT),'manifest':ref(O/'manifest.json'),'source_review_passed':True,'independent_checks_passed':285,'blocking_findings':[],**no};save(O/'freeze.json',freeze)
print(json.dumps({'review':ref(OUT),'manifest':ref(O/'manifest.json'),'freeze':ref(O/'freeze.json'),'checked_files':len(review['checked_files']),'checks_passed':285,'full_port_complete':False},sort_keys=True))
