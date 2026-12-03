"""Read-only accepted force437/current16 boundary; no compiler or FIFO access."""
from pathlib import Path
import hashlib,json,subprocess,sys,tempfile
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert len(sys.argv)==1
idle=L/'hol-native-promise-force-idle-v1.py';assert sha(idle)=='fa996c2f44490c1acc95c20bcda96b0207bcba15fc0ad9345112762de1217cc0'
r=subprocess.run([sys.executable,str(idle)],check=True,capture_output=True,text=True,timeout=60)
read=L/'hol-native-promise-force-retained-parents-review-v1.py';assert sha(read)=='7c284734c414e7c95d8babf87f1d20e8cc7219591baa9fbf4e50289d7d241c86'
D=Path(tempfile.mkdtemp(prefix='conleche-force-current16-'));out=D/'readback.json'
p=subprocess.run([sys.executable,str(read),'--output',str(out)],capture_output=True,text=True,timeout=120)
(D/'stdoutstderr.log').write_text(p.stdout+p.stderr);assert p.returncode==0,(p.stdout,p.stderr)
assert sha(out)=='0ad5cd9cf3ddb186ce5942c05f38e2a9391ba2df2b249e3bec8c11b8d0ceea8e'
d=json.loads(out.read_text());assert d['native_count']==16 and d['linux_terminal_count']==48 and d['linux_live_count_claimed']==0
selected=next(e for e in d['native_parents']if e['identity']['pid']==71438);assert selected['baseline_units']==437
print(json.dumps(dict(status='accepted_force437_current16_verified',baseline_units=437,source_axioms=3,selected_parent=selected['identity'],native_count=16,linux_terminal_count=48,preservation_report_sha256=sha(out),preservation=d,no_compiler_proof_fifo_signal_or_restoration=True),sort_keys=True))
