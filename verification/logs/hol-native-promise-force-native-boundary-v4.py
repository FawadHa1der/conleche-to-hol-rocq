"""Read-only accepted protocol433/current15 boundary; no compiler or FIFO access."""
from pathlib import Path
import hashlib,json,subprocess,sys,tempfile
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert len(sys.argv)==1
idle=L/'hol-native-promise-protocol-after-force-failure3-idle-v1.py';assert sha(idle)=='39fc98b4b8471b75066897718d488dd8fa8f5fb4be86c970d8f9526c4b655e05'
r=subprocess.run([sys.executable,str(idle)],check=True,capture_output=True,text=True,timeout=60)
read=L/'hol-native-parent-preservation-after-force-failure3-review-v1.py';assert sha(read)=='63f35a62dcdfb02c08a5a343f190c19c1283084d5d6867e15605a68fdbe3c2a1'
D=Path(tempfile.mkdtemp(prefix='conleche-force-current15-'));out=D/'readback.json'
p=subprocess.run([sys.executable,str(read),'--output',str(out)],capture_output=True,text=True,timeout=120)
(D/'stdoutstderr.log').write_text(p.stdout+p.stderr);assert p.returncode==0,(p.stdout,p.stderr)
assert sha(out)=='068f91b4d2d960e825c60a2aa46f90d8a0b6f253d6ff35e128a6c855da34b3d0'
d=json.loads(out.read_text());assert d['native_count']==15 and d['linux_terminal_count']==48 and d['linux_live_count_claimed']==0
selected=next(e for e in d['native_parents']if e['identity']['pid']==36025);assert selected['baseline_units']==433
print(json.dumps(dict(status='accepted_protocol433_current15_verified',baseline_units=433,source_axioms=3,selected_parent=selected['identity'],native_count=15,linux_terminal_count=48,preservation_report_sha256=sha(out),preservation=d,no_compiler_proof_fifo_signal_or_restoration=True),sort_keys=True))
