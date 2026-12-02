"""Read-only current14 native identities plus unchanged historical Linux48 evidence.
No Docker, compiler, proof, FIFO content, signal or parent mutation.
"""
from pathlib import Path
import argparse,hashlib,json,stat,subprocess,tempfile,sys
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def load(p):return json.loads(Path(p).read_text())
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);a=ap.parse_args();out=Path(a.output);assert not out.exists()
M=L/'hol-native-table-model-retained-parent-identities-v1.json';assert sha(M)=='327df85c3bfae9b1234dc1bbf922b5b18835b1c965a42cffe922b2eeb395b63f';m=load(M)
assert sha(m['original13_manifest'])==m['original13_manifest_sha256']=='7f2d6e7e3f51f3e4449dd831ec27effe46d2fde98e26285087b54a37e13747e4'
old=load(m['original13_manifest']);assert m['native_parents'][:-1]==old['native_parents'] and len(m['native_parents'])==14
C=Path(m['new_checkpoint']);assert sha(C)==m['new_checkpoint_sha256']=='1edd94ed85caf177241b3c85be71883a30683d4e98d1378e275b99bf7c5b3c50';c=load(C)
last=m['native_parents'][-1];assert last['identity']==c['new_parent_identity'] and last['baseline_sha256']==c['baseline_sha256'] and last['baseline_units']==438
PR=Path(m['old_boundary_reviewer']);assert sha(PR)==m['old_boundary_reviewer_sha256']=='3840860da889266e7c12d345cd9ad7fc424e580d7fdde3fbe262d85e44082431'
T=Path(tempfile.mkdtemp(prefix='conleche-table-model-current14-'));prior=T/'original13-readback.json'
r=subprocess.run([sys.executable,str(PR),'--output',str(prior)],capture_output=True,text=True,timeout=300)
assert r.returncode==0,(r.stdout,r.stderr);assert sha(prior)==m['historical13_boundary_report_sha256'];previous=load(prior)
assert previous['native_count']==13 and previous['linux_terminal_count']==48 and previous['failed_child35793_reaped'] and previous['linux_live_count_claimed']==0
idle=L/'hol-native-table-model-idle-v1.py';assert sha(idle)=='5f4c3fdc289fa7d8dee22a6f61db944ac74e238930f21255cd24b2eedce14941'
r=subprocess.run([sys.executable,str(idle),'--checkpoint',str(C),'--checkpoint-sha256',sha(C)],capture_output=True,text=True,timeout=120)
assert r.returncode==0,(r.stdout,r.stderr);boundary=json.loads(r.stdout);assert boundary['new_parent']==last['identity'] and boundary['no_active_child']
# Exact identity, idle group, child absence, PID file, FIFO metadata and baseline
# checks are the same predicates used by the original13 reviewer, applied to14.
raw=subprocess.check_output(['/bin/ps','-axo','pid=,ppid=,pgid=,rss=,state=,comm='],text=True,timeout=10)
rows=[dict(pid=int(s[0]),ppid=int(s[1]),pgid=int(s[2]),rss_kib=int(s[3]),state=s[4],command=s[5])for line in raw.splitlines()if len(s:=line.split(None,5))==6]
native=[]
for e in m['native_parents']:
 d=e['identity'];pid=d['pid'];D=Path(e['session_directory']);group=[x for x in rows if x['pgid']==d['pgid']]
 assert len(group)==1 and group[0]['pid']==pid and group[0]['state'].startswith('S'),group
 assert not any(x['ppid']==pid for x in rows)
 actual=dict(pid=pid,pgid=d['pgid'],start_lstart=subprocess.check_output(['/bin/ps','-p',str(pid),'-o','lstart='],text=True,timeout=10).strip(),command=subprocess.check_output(['/bin/ps','-p',str(pid),'-o','command='],text=True,timeout=10).strip())
 assert actual==d and (D/'server.pid').read_text()==str(pid)+'\n' and not(D/'active.pid').exists()
 assert stat.S_ISFIFO((D/'queue').stat().st_mode)
 assert sha(D/'baseline-units.txt')==e['baseline_sha256'] and len((D/'baseline-units.txt').read_text().splitlines())==e['baseline_units']
 native.append(dict(identity=actual,baseline_units=e['baseline_units'],idle_group=True,no_children=True,no_active_file=True))
result=dict(status='table_model_current14_native_and48_terminal_historical_read_only_passed',reviewer_sha256=sha(__file__),identity_manifest_sha256=sha(M),checkpoint_sha256=sha(C),native_parents=native,native_count=14,linux_terminal_historical_count=48,linux_live_claim=False,original13_report_preserved_and_rechecked_sha256=sha(prior),failed_promise_boundary_sha256=previous['failed_request_boundary_sha256'],new_table_boundary=boundary,old61_manifest_unchanged=True,no_compiler_proof_fifo_signal_container_or_parent_action=True)
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(status=result['status'],output=str(out),sha256=sha(out)),indent=2))
