"""Read-only historical native429 endpoint plus current14-native/48-terminal boundary.
No compiler, theorem initializer, FIFO access, process signal or restoration.
The old endpoint's retained-Linux text is historical; this wrapper never repeats it as current.
"""
from pathlib import Path
import hashlib,json,subprocess,sys,tempfile
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert len(sys.argv)==1
old=L/'hol-native-static-fourth32-accepted-boundary-v1.py';assert sha(old)=='01cdc21553ce0bdc6ca128282212b6036515ec5f1d65a5c700ce3dcc9c8fd62a'
read=L/'hol-native-parent-preservation-after-promise-failure10-review-v1.py';assert sha(read)=='f3b4673862048a1afd56a3b9f0f6cd3211afee09e25a500c330569d1b810cb1d'
oldrun=subprocess.run([sys.executable,str(old)],check=True,capture_output=True,text=True,timeout=120);historic=json.loads(oldrun.stdout)
assert historic['baseline_units']==429 and historic['source_axioms']==3 and historic['ordered_closed_exports']==171
assert historic['idle']['new_parent']['pid']==3731 and historic['idle']['no_active_child']
D=Path(tempfile.mkdtemp(prefix='conleche-promise-proof-preservation-'));out=D/'readback.json'
r=subprocess.run([sys.executable,str(read),'--output',str(out)],capture_output=True,text=True,timeout=60)
(D/'stdoutstderr.log').write_text(r.stdout+r.stderr);assert r.returncode==0,(r.returncode,r.stdout,r.stderr)
assert sha(out)=='89aee896420aeeedd9aa0699a1152ae8821fa9fa0dc9fb339ec7504ecd4671a8'
p=json.loads(out.read_text());assert p['native_count']==14 and p['linux_terminal_count']==48 and p['linux_live_count_claimed']==0 and len(p['complete_failed_request_chain'])==10
selected=next(e for e in p['native_parents']if e['identity']['pid']==3731)
assert selected['identity']==historic['idle']['new_parent']and selected['baseline_units']==429
print(json.dumps(dict(status='promise_native429_exact_boundary_and14_live48_terminal_verified',baseline_units=429,source_axioms=3,
 selected_parent=selected['identity'],historical_endpoint_review=historic,historical_endpoint_retention_label_is_not_current=True,
 native_count=14,linux_terminal_count=48,preservation=p,preservation_report=str(out),preservation_report_sha256=sha(out),
 failed_promise_boundaries=p['complete_failed_request_chain'],
 no_compiler_proof_fifo_signal_or_restoration=True),sort_keys=True))
