"""Read-only verifier of a successfully recorded native foundation parent.
No FIFO writes, process signals, GC command, compilation or proof execution.
"""
from pathlib import Path
import argparse,hashlib,json,re,stat,subprocess
R=Path(__file__).resolve().parents[3]
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
ap=argparse.ArgumentParser();ap.add_argument('--checkpoint',required=True);ap.add_argument('--checkpoint-sha256',required=True);a=ap.parse_args()
p=Path(a.checkpoint);assert sha(p)==a.checkpoint_sha256;d=json.loads(p.read_text())
assert d['status']=='native_foundation17_baseline_ready_pending_independent_review'
assert d['persistent_server_retained'] and d['no_active_child'] and d['no_target_request_sent']
assert d['guard_stop']is None and d['exception']is None and d['cleanup']==[]
P=R/'port/verification/logs/hol-native-foundation17-start-proposal-v1.json';assert sha(P)==d['proposal_sha256'];m=json.loads(P.read_text())
for path,h in m['pinned_files'].items():assert sha(path)==h,('changed pin',path)
D=Path(m['session_directory']);pid=d['pid'];assert (D/'server.pid').read_text()==str(pid)+'\n'
assert not(D/'active.pid').exists();assert stat.S_ISFIFO((D/'queue').stat().st_mode)
assert sha(D/'baseline-units.txt')==d['baseline_sha256']
assert (D/'baseline-units.txt').read_text().splitlines()==m['expected_baseline_units']
assert sha(d['export_ledger'])==d['export_ledger_sha256']
log=Path(d['log']).read_bytes();n=d['startup_log_bytes'];assert hashlib.sha256(log[:n]).hexdigest()==d['startup_log_sha256']
raw=subprocess.check_output(['/bin/ps','-axo','pid=,ppid=,pgid=,rss=,state=,comm='],text=True,timeout=10)
rows=[dict(pid=int(s[0]),ppid=int(s[1]),pgid=int(s[2]),rss_kib=int(s[3]),state=s[4],command=s[5])for line in raw.splitlines()if len(s:=line.split(None,5))==6]
group=[x for x in rows if x['pgid']==pid];assert len(group)==1 and group[0]['pid']==pid and group[0]['state'].startswith('S'),group
assert not any(x['ppid']==pid for x in rows)
start=subprocess.check_output(['/bin/ps','-p',str(pid),'-o','lstart='],text=True,timeout=10).strip()
command=subprocess.check_output(['/bin/ps','-p',str(pid),'-o','command='],text=True,timeout=10).strip()
assert dict(pid=pid,pgid=pid,start_lstart=start,command=command)==d['idle_identity']
print(json.dumps(dict(status='native_foundation17_exact_parent_idle_verified',pid=pid,identity=d['idle_identity'],baseline_units=len(d['baseline_units']),export_count=d['export_count'],no_active_child=True,read_only=True)))
