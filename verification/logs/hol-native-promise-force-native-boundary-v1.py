"""Read-only accepted protocol433/current15 boundary; no compiler or FIFO access."""
from pathlib import Path
import hashlib,json,subprocess,sys,tempfile
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert len(sys.argv)==1
idle=L/'hol-native-promise-protocol-idle-v1.py';assert sha(idle)=='113ba70b707f669f394627f7e596c2f5f6512894bc6b2a2f0ef12f09e1543a92'
r=subprocess.run([sys.executable,str(idle)],check=True,capture_output=True,text=True,timeout=60)
read=L/'hol-native-promise-protocol-retained-parents-review-v1.py';assert sha(read)=='7e429321fd98d0130e8915ec26290217817c23b55efb51d5dcb64e8366ef4024'
D=Path(tempfile.mkdtemp(prefix='conleche-force-current15-'));out=D/'readback.json'
p=subprocess.run([sys.executable,str(read),'--output',str(out)],capture_output=True,text=True,timeout=120)
(D/'stdoutstderr.log').write_text(p.stdout+p.stderr);assert p.returncode==0,(p.stdout,p.stderr)
assert sha(out)=='81d09f1a2e682786c1964fc81a14163acf7a9ab55b064b9956d3de88c1ae5411'
d=json.loads(out.read_text());assert d['native_count']==15 and d['linux_terminal_count']==48 and d['linux_live_count_claimed']==0
selected=next(e for e in d['native_parents']if e['identity']['pid']==36025);assert selected['baseline_units']==433
print(json.dumps(dict(status='accepted_protocol433_current15_verified',baseline_units=433,source_axioms=3,selected_parent=selected['identity'],native_count=15,linux_terminal_count=48,preservation_report_sha256=sha(out),preservation=d,no_compiler_proof_fifo_signal_or_restoration=True),sort_keys=True))
