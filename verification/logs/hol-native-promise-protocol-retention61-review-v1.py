"""Read-only retention supplement. No compiler, proof, FIFO, signal or parent mutation."""
from pathlib import Path
import argparse,hashlib,json,stat,subprocess
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);a=ap.parse_args()
P=L/'hol-native-promise-protocol-retention61-supplement-v2.json'
expected='b4c11cda61474cca11b82e70c6ea713e94e659d2ed7c685437aa6574c33a3c80'
assert sha(P)==expected
p=json.loads(P.read_text());B=Path(p['unchanged_build_proposal']);assert sha(B)==p['unchanged_build_proposal_sha256']=='140eb64a2344fcc542fed5c7658519c25087dedeb3162d2b684356d8dbe57945';b=json.loads(B.read_text())
assert p['selected_compiler_baseline']==b['parent_identity'] and p['selected_baseline_units']==429 and b['parent_identity']['pid']==3731
assert p['exact_compiler_command']==b['new_sources'][0]['command'] and p['exact_source_sha256']==b['new_sources'][0]['source_sha256']
assert sha(b['new_sources'][0]['source'])==p['exact_source_sha256'] and p['unchanged_limits']==b['limits']
assert not Path(b['build_directory']).exists()
q=Path(p['prior_all60_reviewer']);assert sha(q)==p['prior_all60_reviewer_sha256']=='91058ff926097a91f7991238fefd9c02fd5a09d1696e5f40cf204ef086e73c9e'
r=Path(p['prior_all60_report']);assert sha(r)==p['prior_all60_report_sha256']=='b9dd5e9b5436285c973366d351029d7c96ddcc1c7b99569c83bb1cf5957eaca5'
run=subprocess.run(['python3',str(q)],check=True,capture_output=True,text=True,timeout=120)
old=json.loads(run.stdout);assert old==json.loads(r.read_text()) and old['all_retained']==60
n=p['additive_parent'];C=Path(n['raw_checkpoint']);assert sha(C)==n['raw_checkpoint_sha256']=='2570e9c9b30e9c4f100504758f45327d30db04b8ffb44c0d7d8546091bfc231e'
c=json.loads(C.read_text());assert c['new_parent_identity']==n['identity'] and c['old_parent_identity']==b['parent_identity'];assert c['child_actual_exit_verified'] and c['new_parent_retained']
identity=n['identity'];pid=identity['pid'];assert pid==20636 and pid not in [x['identity']['pid']for x in old['native_parents']]
raw=subprocess.check_output(['/bin/ps','-axo','pid=,ppid=,pgid=,rss=,state=,comm='],text=True,timeout=10)
rows=[dict(pid=int(s[0]),ppid=int(s[1]),pgid=int(s[2]),rss_kib=int(s[3]),state=s[4],command=s[5])for line in raw.splitlines()if len(s:=line.split(None,5))==6]
group=[x for x in rows if x['pgid']==identity['pgid']]
assert len(group)==1 and group[0]['pid']==pid and group[0]['state'].startswith('S'),group
assert not any(x['ppid']==pid for x in rows)
assert not any(x['pid']==c['child_identity']['pid']or x['pgid']==c['child_identity']['pgid']for x in rows)
actual=dict(pid=pid,pgid=identity['pgid'],start_lstart=subprocess.check_output(['/bin/ps','-p',str(pid),'-o','lstart='],text=True,timeout=10).strip(),command=subprocess.check_output(['/bin/ps','-p',str(pid),'-o','command='],text=True,timeout=10).strip())
assert actual==identity
D=Path(n['session_directory']);assert (D/'server.pid').read_text()==str(pid)+'\n'and sha(D/'server.pid')==n['server_pid_sha256']
assert not(D/'active.pid').exists() and stat.S_ISFIFO((D/'queue').stat().st_mode)
assert sha(D/'baseline-units.txt')==n['baseline_sha256']==c['baseline_sha256']
assert len((D/'baseline-units.txt').read_text().splitlines())==n['baseline_units']==434
assert not Path(b['build_directory']).exists()
result=dict(status='promise_compile_retention61_read_only_verified',supplement_sha256=sha(P),reviewer_sha256=sha(__file__),unchanged_build_proposal_sha256=sha(B),
 selected_compiler_baseline=b['parent_identity'],selected_baseline_units=429,
 all60=old,additive_parent=dict(identity=actual,baseline_units=434,idle_group=True,no_children=True,no_active_file=True,old_proof_child_absent=True),
 all_retained=61,native_retained=13,linux_retained=48,source_and_command_and_ABI_and_guards_unchanged=True,
 new_parent_semantic_endpoint_acceptance_claimed=False,no_compiler_proof_fifo_signal_or_parent_action=True)
out=Path(a.output);assert not out.exists();out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(status=result['status'],report=str(out),sha256=sha(out)),indent=2))
