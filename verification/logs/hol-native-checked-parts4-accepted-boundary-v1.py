"""Read-only fixed accepted endpoint binding for no-argument boundary callers."""
from pathlib import Path
import hashlib,subprocess,sys
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
assert len(sys.argv)==1
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
review=L/'hol-native-checked-parts4-endpoint-review-v1.py'
checkpoint=L/'hol-native-checked-parts4-warm-attempt2-checkpoint.json'
assert sha(review)=='dc960e84fc57a8181f07fbe99bd1973f25bf6ac60abf2a832dc238668ce3b712'
assert sha(checkpoint)=='0425bc0c8c5ba6d49fb7c760540d0aa6a7479c4c360f6d7be411f148dff22b95'
r=subprocess.run([sys.executable,str(review),'--checkpoint',str(checkpoint),'--checkpoint-sha256',sha(checkpoint)],check=True,capture_output=True,text=True,timeout=120)
print(r.stdout,end='')
