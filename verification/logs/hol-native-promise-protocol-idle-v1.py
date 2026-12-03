"""Read-only exact promise21 endpoint/old-parent identity and queue boundary.
No compiler, HOL initializer, FIFO content access, signals or parent mutation.
"""
from pathlib import Path
import hashlib,json,re,stat,subprocess
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def loadref(e):
 assert sha(e['path'])==e['sha256'];return json.loads(Path(e['path']).read_text())
M=L/'hol-native-promise-protocol-endpoint-plan-v1.json';assert sha(M)=='23940dbf6fb9e217b0b55ba747571fd3bb45c6034a6660f77f82dc357d2c1bdf';m=json.loads(M.read_text())
c=loadref(m['proof_checkpoint']);q=loadref(m['proof_proposal']);p=loadref(q['base_proposal']);p.update(q['overrides']);p['limits']=q['limits']
assert c['proposal_sha256']==m['proof_proposal']['sha256']and c['status']=='native_promise_protocol_proof_ready_pending_independent_review'
assert c['new_parent_retained']and c['child_actual_exit_verified']and c['old_parent_never_signalled']
assert c['guard_stop']is None and c['exception']is None and c['cleanup']==[]and c['closed_exports']==21 and c['source_axioms']==3
assert c['limits']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=4194304)
pins=dict(p['pinned_files'])
for f,h in q['additional_pins'].items():
 if f in pins:assert pins[f]==h
 pins[f]=h
for f,h in pins.items():assert sha(f)==h,('changed pin',f)
N=Path(p['new_session_directory']);O=Path(p['old_session_directory']);new=c['new_parent_identity'];old=c['old_parent_identity'];child=c['child_identity']
assert new==m['expected_new_parent']and old==p['old_parent_identity']
assert sha(N/'baseline-units.txt')==c['baseline_sha256']and (N/'baseline-units.txt').read_text().splitlines()==c['new_baseline_units']==p['expected_baseline_units']and len(c['new_baseline_units'])==433
assert (N/'origin.txt').read_text().splitlines()==[str(child['pid']),str(new['pid']),str(new['pgid']),p['nonce']]
assert sha(c['target_log'])==c['target_log_sha256'];tail=Path(c['target_log']).read_text()
for marker in p['required_fresh_log_markers']:assert tail.count(marker)==1,marker
for bad in p['forbidden_markers']:assert bad not in tail,bad
names=[n.split('.',1)[1]for n in p['expected_exports']]
assert re.findall(r'^\[SOURCE PROMISE STAGE\] (\S+)$',tail,re.M)==names
assert re.findall(r'^\[SOURCE ACTUAL PROMISE PROTOCOL VERIFIED\] (\S+)$',tail,re.M)==names
markers=['[NATIVE PROMISE PROTOCOL ADMITTED] '+str(child['pid'])+' '+p['nonce'],
 '[NATIVE PROMISE PROTOCOL EXPORT AUDIT PASS] closed_exports=21 exactly_three_source_axioms=true',
 '[NATIVE PROMISE PROTOCOL SERVER STARTED] '+str(new['pid']),
 '[NATIVE STATIC FOURTH32 PASS]','[NATIVE STATIC FOURTH32 CHILD EXIT] 0','[NATIVE STATIC FOURTH32 READY]']
assert all(tail.count(x)==1 for x in markers)and [tail.index(x)for x in markers]==sorted(tail.index(x)for x in markers)
assert tail.endswith('[NATIVE STATIC FOURTH32 CHILD EXIT] 0\n[NATIVE STATIC FOURTH32 READY]\n')
assert sha(c['export_ledger'])==c['export_ledger_sha256'];ledger=json.loads(Path(c['export_ledger']).read_text())
exports=re.findall(r'^\[NATIVE PROMISE PROTOCOL EXPORT\] (\S+) ([0-9a-f]+)$',tail,re.M)
assert [n for n,v in exports]==[x['name']for x in ledger]==p['expected_exports']and len(exports)==21
for row,(name,hexvalue)in zip(ledger,exports):
 assert row['name']==name and row['hypotheses']==[]and row['encoding']=='native_export_term-v1'and row['conclusion_hex']==hexvalue
 assert hashlib.sha256(bytes.fromhex(hexvalue)).hexdigest()==row['conclusion_sha256']
positions=[tail.index('[NATIVE PROMISE PROTOCOL EXPORT] '+n+' ')for n in p['expected_exports']]
assert positions==sorted(positions)and positions[-1]<tail.index(markers[1])
log=Path(c['new_session_log']).read_bytes();assert len(log)==c['new_session_log_bytes']and sha(c['new_session_log'])==c['new_session_log_sha256']
assert log.decode()=='[NATIVE PROMISE PROTOCOL BASELINE] units=433 nonce='+p['nonce']+'\n[NATIVE PROMISE PROTOCOL READY]\n'
oldlog=(O/'session.log').read_bytes();assert oldlog[c['old_log_offset']:]==tail.encode()
raw=subprocess.check_output(['/bin/ps','-axo','pid=,ppid=,pgid=,rss=,state=,comm='],text=True,timeout=10)
rows=[dict(pid=int(s[0]),ppid=int(s[1]),pgid=int(s[2]),rss_kib=int(s[3]),state=s[4],command=s[5])for line in raw.splitlines()if len(s:=line.split(None,5))==6]
for ident,D in [(old,O),(new,N)]:
 pid=ident['pid'];assert (D/'server.pid').read_text()==str(pid)+'\n'and not(D/'active.pid').exists()and stat.S_ISFIFO((D/'queue').stat().st_mode)
 group=[x for x in rows if x['pgid']==ident['pgid']];assert len(group)==1 and group[0]['pid']==pid and group[0]['state'].startswith('S'),group
 assert not any(x['ppid']==pid for x in rows)
 actual=dict(pid=pid,pgid=ident['pgid'],start_lstart=subprocess.check_output(['/bin/ps','-p',str(pid),'-o','lstart='],text=True,timeout=10).strip(),command=subprocess.check_output(['/bin/ps','-p',str(pid),'-o','command='],text=True,timeout=10).strip())
 assert actual==ident
assert not[x for x in rows if x['pgid']==child['pgid']]
if any(x['pid']==child['pid']for x in rows):assert subprocess.check_output(['/bin/ps','-p',str(child['pid']),'-o','lstart='],text=True,timeout=10).strip()!=child['start_lstart']
print(json.dumps(dict(status='native_promise_protocol_exact_parents_idle_verified',plan_sha256=sha(M),checkpoint_sha256=m['proof_checkpoint']['sha256'],new_parent=new,old_parent=old,baseline_units=433,closed_exports=21,source_axioms=3,no_active_child=True,complete_success_suffix_sha256=c['target_log_sha256'],no_unreviewed_trailing_log=True,read_only=True),sort_keys=True))
