"""Read-only exact4GiB admission derivative, compiled objects and retention review."""
from pathlib import Path
import argparse,ast,difflib,hashlib,json,subprocess,sys,tempfile
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def load(p):return json.loads(Path(p).read_text())
def ref(x):
 p=Path(x['path']);assert sha(p)==x['sha256'];return p
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);ap.add_argument('--live-readback',action='store_true');args=ap.parse_args();out=Path(args.output);assert not out.exists()
P=L/'hol-native-promise-protocol-proof-4gib-plan-v1.json';assert sha(P)=='ad2ef46b548066cb9b6e8ffbca154c7e31b91e863d7d57bb25d032e2c5bcc5ba';p=load(P)
for x in p.values():
 if isinstance(x,dict)and 'path'in x and 'sha256'in x:ref(x)
oldq=load(ref(p['old_proposal']));q=load(ref(p['new_proposal']));old=ref(p['old_runner']);new=ref(p['new_runner']);before=old.read_text();after=new.read_text();ast.parse(after)
expected=before.replace('proof-proposal-v10.json','proof-proposal-v11.json').replace(p['old_decl'],p['new_decl'])
a="assert d['limits']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)";assert expected.count(a)==2
i=expected.rfind(a);expected=expected[:i]+expected[i:].replace(a,a.replace('6291456','4194304'),1)
a="initial=host();assert initial['actual_free_kib']>=6291456 and initial['pressure_free_percent']>=20,initial";assert expected.count(a)==1;expected=expected.replace(a,a.replace('6291456','4194304'))
assert after==expected and sha(new)==q['runner_sha256']
assert ref(p['runner_diff']).read_text()==''.join(difflib.unified_diff(before.splitlines(True),after.splitlines(True),fromfile=str(old),tofile=str(new)))
assert before[before.index('def write_complete'):before.index('old=d[')]==after[after.index('def write_complete'):after.index('old=d[')]
marker="assert any(x['pgid']==os.getpgrp()for x in rows()),'monitor invisible'";assert before[before.index(marker):]==after[after.index(marker):]
original=dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
assert oldq['limits']==original and q['limits']==dict(original,prelaunch_free_kib=4194304)
assert set(q)==set(oldq)
for k in set(q)-{'status','runner','runner_sha256','limits','additional_pins'}:assert q[k]==oldq[k],k
assert q['runner']==str(new)
for f,h in oldq['additional_pins'].items():assert q['additional_pins'][f]==h
base=load(ref(q['base_proposal']));pins=dict(base['pinned_files'])
for f,h in q['additional_pins'].items():
 if f in pins:assert pins[f]==h
 pins[f]=h
for f,h in pins.items():assert sha(f)==h,('changed pin',f)
request='\t'.join(q['overrides']['load_objects'])+'\n'
assert len(request.encode())==q['overrides']['request_bytes']==672 and hashlib.sha256(request.encode()).hexdigest()==q['overrides']['request_sha256']
assert q['overrides']==oldq['overrides']
resource=load(ref(p['resource_review']));assert resource['budget']==dict(monitored_new_group_cap_kib=1048576,minimum_live_free_kib=2097152,additional_admission_margin_kib=1048576)
assert sum(resource['budget'].values())==q['limits']['prelaunch_free_kib']
assert all(not e['new_parent_retained']for e in resource['prior_executed_samples'])
wrapper=L/'hol-native-promise-protocol-proof-4gib-run-v1.py';wt=wrapper.read_text();ast.parse(wt)
oldwrapper=L/'hol-native-promise-protocol-drive-history-recipe-run-v1.py';ot=oldwrapper.read_text()
assert wt[wt.index('def helper_group'):wt.index("\nresult=dict(status='proof_only_retry_not_completed'")]==ot[ot.index('def helper_group'):ot.index('\ndef additions')].replace('proof-attempt10-','proof-attempt11-')
assert 'assert args.run_reviewed' in wt and 'automatic_retry_performed=False' in wt and 'acceptance_promotion_performed=False' in wt
assert wt.count('pr,pw=run_helper(')==1 and 'one_proof_returned_success_pending_independent_endpoint_review'in wt
paths=[p['unused_request_directory'],p['unused_session_directory'],p['future_stage']['stdoutstderr'],p['future_stage']['wrapper'],p['future_stage']['receipt']]+p['future_archives']+[str(L/'hol-native-promise-protocol-proof-4gib-attempt1-result.json')]
assert len(paths)==len(set(paths))and all(not Path(f).exists()for f in paths)
boundary=None
if args.live_readback:
 t=Path(tempfile.mkdtemp(prefix='conleche-promise-4gib-preflight-'));f=t/'preservation.json'
 r=subprocess.run([sys.executable,str(ref(p['preservation_reviewer'])),'--output',str(f)],capture_output=True,text=True,timeout=120)
 assert r.returncode==0,(r.stdout,r.stderr);assert sha(f)==p['preservation_expected']['sha256'];boundary=load(f)
 assert boundary['executed_failed_requests']==9 and boundary['native_live']==14 and boundary['current_boundary_unchanged']and boundary['proof_request_not_created']
assert all(not Path(f).exists()for f in paths)
d=dict(status='proof_only4gib_preflight_derivative_review_passed_no_execution',plan_sha256=sha(P),reviewer_sha256=sha(__file__),new_proposal_sha256=sha(ref(p['new_proposal'])),new_runner_sha256=sha(new),wrapper_sha256=sha(wrapper),pins=len(pins),source13_controls11_bytes_and_ABI_preserved=True,original_limits=original,proposed_limits=q['limits'],runtime_monitor_cleanup_identity_framing_exact=True,new_group_and_live_reserve_margin_kib=resource['budget'],actual_prelaunch10_review=boundary,live_readback_skipped=not args.live_readback,executed_failed_request_count=9,request_bytes=672,no_compiler_proof_fifo_signal_or_parent_action=True)
with out.open('x')as f:json.dump(d,f,indent=2);f.write('\n')
print(json.dumps(dict(status=d['status'],report=str(out),sha256=sha(out)),indent=2))
