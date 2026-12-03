"""Read-only accepted protocol433/current15 boundary; no compiler or FIFO access."""
from pathlib import Path
import hashlib,json,subprocess,sys,tempfile
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert len(sys.argv)==1
idle=L/'hol-native-promise-protocol-after-force-failure1-idle-v1.py';assert sha(idle)=='2a28948ee5d66731dc009a3394dca774aa28ee973507e56ffa58e3af83449538'
r=subprocess.run([sys.executable,str(idle)],check=True,capture_output=True,text=True,timeout=60)
read=L/'hol-native-parent-preservation-after-force-failure1-review-v1.py';assert sha(read)=='578242425221ff068493f767b7487379caea64f154ab9e2a8699a283b6f2c8b5'
D=Path(tempfile.mkdtemp(prefix='conleche-force-current15-'));out=D/'readback.json'
p=subprocess.run([sys.executable,str(read),'--output',str(out)],capture_output=True,text=True,timeout=120)
(D/'stdoutstderr.log').write_text(p.stdout+p.stderr);assert p.returncode==0,(p.stdout,p.stderr)
assert sha(out)=='564bf6ca748a27b505a22c1ff8be4699013ba60b572ab24129cbfbcb24817262'
d=json.loads(out.read_text());assert d['native_count']==15 and d['linux_terminal_count']==48 and d['linux_live_count_claimed']==0
selected=next(e for e in d['native_parents']if e['identity']['pid']==36025);assert selected['baseline_units']==433
print(json.dumps(dict(status='accepted_protocol433_current15_verified',baseline_units=433,source_axioms=3,selected_parent=selected['identity'],native_count=15,linux_terminal_count=48,preservation_report_sha256=sha(out),preservation=d,no_compiler_proof_fifo_signal_or_restoration=True),sort_keys=True))
