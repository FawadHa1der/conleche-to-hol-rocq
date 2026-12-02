"""Read-only verification of the recorded fresh table-input proof endpoint and old parent.
No FIFO, signal, GC, compiler or proof action is performed.
"""
from pathlib import Path
import argparse,hashlib,json,re,stat,subprocess
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
ap=argparse.ArgumentParser();ap.add_argument('--checkpoint',required=True);ap.add_argument('--checkpoint-sha256',required=True);a=ap.parse_args()
p=Path(a.checkpoint);assert sha(p)==a.checkpoint_sha256;d=json.loads(p.read_text())
assert d['status']=='native_fresh_table_inputs_proof_ready_pending_independent_review'
assert d['new_parent_retained']and d['child_actual_exit_verified']
assert d['guard_stop']is None and d['exception']is None and d['cleanup']==[]
assert d['closed_exports']==1 and d['source_axioms']==3
P=L/'hol-native-fresh-table-inputs-proof-proposal-v1.json';assert sha(P)==d['proposal_sha256'];m=json.loads(P.read_text())
for path,h in m['pinned_files'].items():assert sha(path)==h,('changed pin',path)
N=Path(m['new_session_directory']);O=Path(m['old_session_directory']);new=d['new_parent_identity'];old=d['old_parent_identity'];child=d['child_identity']
assert old==m['old_parent_identity'];assert sha(N/'baseline-units.txt')==d['baseline_sha256']
assert (N/'baseline-units.txt').read_text().splitlines()==d['new_baseline_units']==m['expected_baseline_units']
assert len(d['new_baseline_units'])==434
assert (N/'origin.txt').read_text().splitlines()==[str(child['pid']),str(new['pid']),str(new['pgid']),m['nonce']]
assert sha(d['target_log'])==d['target_log_sha256'];tail=Path(d['target_log']).read_text()
for marker in m['required_fresh_log_markers']:assert tail.count(marker)==1,marker
for bad in m['forbidden_markers']:assert bad not in tail
assert tail.count('[NATIVE STATIC FOURTH32 PASS]')==tail.count('[NATIVE STATIC FOURTH32 CHILD EXIT] 0')==tail.count('[NATIVE STATIC FOURTH32 READY]')==1
assert tail.index('[NATIVE FRESH TABLE INPUTS EXPORT AUDIT PASS]')<tail.index('[NATIVE FRESH TABLE INPUTS SERVER STARTED]')<tail.index('[NATIVE STATIC FOURTH32 PASS]')<tail.index('[NATIVE STATIC FOURTH32 CHILD EXIT] 0')<tail.index('[NATIVE STATIC FOURTH32 READY]')
assert sha(d['export_ledger'])==d['export_ledger_sha256'];ledger=json.loads(Path(d['export_ledger']).read_text());assert [x['name']for x in ledger]==m['expected_exports']
exports=re.findall(r'^\[NATIVE FRESH TABLE INPUTS EXPORT\] (\S+) ([0-9a-f]+)$',tail,re.M);assert [n for n,v in exports]==m['expected_exports']
for row,(name,hexvalue)in zip(ledger,exports):
 assert row['name']==name and row['hypotheses']==[] and row['conclusion_hex']==hexvalue
 assert hashlib.sha256(bytes.fromhex(hexvalue)).hexdigest()==row['conclusion_sha256']
log=Path(d['new_session_log']).read_bytes();n=d['new_session_log_bytes'];assert hashlib.sha256(log[:n]).hexdigest()==d['new_session_log_sha256']
assert '[NATIVE FRESH TABLE INPUTS READY]'in log[:n].decode()
oldlog=(O/'session.log').read_bytes();offset=d['old_log_offset'];assert oldlog[offset:offset+len(tail.encode())]==tail.encode()
raw=subprocess.check_output(['/bin/ps','-axo','pid=,ppid=,pgid=,rss=,state=,comm='],text=True,timeout=10)
rows=[dict(pid=int(s[0]),ppid=int(s[1]),pgid=int(s[2]),rss_kib=int(s[3]),state=s[4],command=s[5])for line in raw.splitlines()if len(s:=line.split(None,5))==6]
for identity,D in [(old,O),(new,N)]:
 pid=identity['pid'];assert (D/'server.pid').read_text()==str(pid)+'\n';assert not(D/'active.pid').exists();assert stat.S_ISFIFO((D/'queue').stat().st_mode)
 group=[x for x in rows if x['pgid']==identity['pgid']];assert len(group)==1 and group[0]['pid']==pid and group[0]['state'].startswith('S'),group
 assert not any(x['ppid']==pid for x in rows)
 start=subprocess.check_output(['/bin/ps','-p',str(pid),'-o','lstart='],text=True,timeout=10).strip()
 command=subprocess.check_output(['/bin/ps','-p',str(pid),'-o','command='],text=True,timeout=10).strip()
 assert dict(pid=pid,pgid=identity['pgid'],start_lstart=start,command=command)==identity
# The recorded target must not still be the same process; later unrelated PID
# reuse is distinguished by its actual birth, without any signal or mutation.
if any(x['pid']==child['pid']for x in rows):
 birth=subprocess.check_output(['/bin/ps','-p',str(child['pid']),'-o','lstart='],text=True,timeout=10).strip()
 assert birth!=child['start_lstart'],'original target still present'
print(json.dumps(dict(status='native_fresh_table_inputs_exact_parents_idle_verified',new_parent=new,old_parent=old,baseline_units=434,closed_exports=1,source_axioms=3,no_active_child=True,read_only=True)))
