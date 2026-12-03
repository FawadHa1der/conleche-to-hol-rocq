"""Read-only cohort source-admission policy and prelaunch-stop review. No compiler/proof/FIFO action."""
from pathlib import Path
import argparse,hashlib,json,stat,difflib,subprocess,tempfile,sys,ast
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 p=Path(p).resolve(strict=True);assert stat.S_ISREG(p.lstat().st_mode);return hashlib.sha256(p.read_bytes()).hexdigest()
def ref(e):assert sha(e['path'])==e['sha256'];return Path(e['path'])
def load(p):return json.loads(Path(p).read_text())
a=argparse.ArgumentParser();a.add_argument('--output',required=True);a.add_argument('--live-readback',action='store_true');args=a.parse_args();out=Path(args.output);assert not out.exists()
P=L/'hol-native-promise-force-source3gib-plan-v1.json';assert sha(P)=='e3e9610f85003d262045d9788edd1b9890f186f64c7f1225f25bd7340e93620e';p=load(P);old=load(ref(p['preserved_source_proposal']));new=load(ref(p['new_source_proposal']));delta=load(ref(p['builder_delta']));assessment=load(ref(p['resource_assessment']));stop=load(ref(p['prelaunch_stop']))
assert new['source']==old['source']==p['unchanged_source']and new['source_plan']==old['source_plan']==p['unchanged_source_plan']
assert new['current_boundary']==old['current_boundary']==p['unchanged_boundary']
allowed=set(p['allowed_proposal_changes']);assert set(old)==set(new)and all(old[k]==new[k]for k in old if k not in allowed)
assert new['command']==[x.replace(old['build_directory'],new['build_directory'])for x in old['command']]
assert old['limits']==dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
assert new['limits']==dict(old['limits'],prelaunch_free_kib=3145728)==assessment['proposed_limits']
assert new['limits']['prelaunch_free_kib']==new['limits']['group_rss_kib']+new['limits']['host_free_kib']
base=load(ref(new['base_proposal']));pins=dict(base['pinned_files'])
for path,h in old['additional_pins'].items():assert new['additional_pins'][path]==h
for path,h in new['additional_pins'].items():
 if path in pins:assert pins[path]==h
 pins[path]=h
for path,h in pins.items():assert sha(path)==h,('pin',path)
before=ref(delta['template']).read_text();after=ref(delta['current']).read_text();expected=before
assert len(delta['replacements'])==5
for item in delta['replacements']:assert expected.count(item['before'])==1;expected=expected.replace(item['before'],item['after'])
assert after==expected and new['builder']==delta['current']['path']and new['builder_sha256']==delta['current']['sha256']
assert ref(delta['diff']).read_text()==''.join(difflib.unified_diff(before.splitlines(True),after.splitlines(True),fromfile=delta['template']['path'],tofile=delta['current']['path']))
ast.parse(after)
# Apart from admission declaration, original host sampler/group observer and full run/finally/ABI body are identical.
assert before[before.index('def host():'):before.index('def preflight(')]==after[after.index('def host():'):after.index('def preflight(')]
assert before[before.index('    fresh=preflight(prelaunch);'):]==after[after.index('    fresh=preflight(prelaunch);'):]
for literal in ['rss>cap',"h['free_kib']<2097152", "h['free_percent']<20",'time.sleep(.1)','start_new_session=True','p.wait(timeout=5)','os.killpg(p.pid,signal.SIGKILL)']:assert literal in after
observations=[]
for sample in assessment['historical_samples']:
 c=load(ref(sample['checkpoint']));w=load(ref(sample['wrapper']));assert c['kernel_or_session_not_executed']and len(c['commands'])==1
 x=c['commands'][0];assert x['passed']and x['exit_code']==0 and x['guard_stop']is None and x['cleanup']==x['remaining_group']==[]
 assert w['helper_exit_code']==0 and w['helper_reaped']and w['remaining_helper_group']==[]
 for a,b in [('seconds','seconds'),('sampled_peak_group_rss_kib','peak_group_rss_kib'),('minimum_actual_free_kib','minimum_free_kib'),('minimum_free_percent','minimum_free_percent')]:assert sample[a]==x[b]
 assert x['group_rss_cap_kib']==1048576 and x['prelaunch_free_floor_kib']==6291456 and x['deadline_seconds']==30
 observations.append(sample)
w=load(ref(stop['wrapper']));log=ref(stop['stdoutstderr']).read_text();r=load(ref(stop['result']));ref(stop['recipe']);ref(stop['source_proposal'])
assert w['helper_pid']==stop['helper_pid']==68161 and w['helper_exit_code']==1 and w['helper_reaped']and w['remaining_helper_group']==[]and w['exception']is None and w['raw_checkpoint_absent']
assert w['stdoutstderr_sha256']==stop['stdoutstderr']['sha256']and w['helper_group_readback_error']is None
assert "AssertionError: {'free_kib': 6204400, 'free_percent': 83}"in log and 'initial=preflight()'in log
assert r['source_compile_count']==0 and r['stages']==[]and not r['automatic_retry_performed']and not r['acceptance_promotion_performed']
for x in stop['absent_paths']+[new['build_directory'],new['future_receipt'],new['future_stdoutstderr'],new['future_wrapper']]:assert not Path(x).exists(),x
parents=None
if args.live_readback:
 t=Path(tempfile.mkdtemp(prefix='force-source3gib-readonly-'));o=t/'report.json';x=subprocess.run([sys.executable,str(ref(new['current_boundary']['reviewer'])),'--output',str(o)],capture_output=True,text=True,timeout=180);assert x.returncode==0,(x.stdout,x.stderr)
 assert sha(o)==new['current_boundary']['expected_report']['sha256'];parents=load(o);assert parents['native_count']==15 and parents['force_executed_failure_count']==4
 rows=subprocess.check_output(['/bin/ps','-axo','pid=,pgid='],text=True,timeout=10).splitlines();assert not any(stop['helper_pid']in [int(x)for x in row.split()]for row in rows)
result=dict(status='source3GiB_policy_metadata_passed_no_execution',plan_sha256=sha(P),reviewer_sha256=sha(__file__),pins=len(pins),source_unchanged=new['source'],new_limits=new['limits'],historical_samples=observations,sampled_peaks_not_hard_maxima=True,host_and_group_observers_identical=True,full_runtime_monitor_cleanup_and_ABI_tail_identical=True,preserved_no_launch_source_stop=True,force_executed_failures_unchanged=4,current15=parents,no_compiler_proof_FIFO_or_parent_action=True,control_and_proof_guards_unchanged=True)
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(status=result['status'],output=str(out),sha256=sha(out)),indent=2))
