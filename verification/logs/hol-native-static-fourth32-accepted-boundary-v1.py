"""Read-only fixed accepted endpoint binding for no-argument boundary callers."""
from pathlib import Path
import hashlib,subprocess,sys
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
assert len(sys.argv)==1
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
review=L/'hol-native-static-fourth32-endpoint-review-v1.py'
checkpoint=L/'hol-native-static-fourth32-warm-attempt1-checkpoint.json'
assert sha(review)=='1bcd3252d4b053efb6ac01d4b55125a8124828f79b05f04d4e86125a40822ecc'
assert sha(checkpoint)=='b9667be87b2fc69c9add99c25fc9d99431543abb82c26df36bd27118b76fc2a9'
r=subprocess.run([sys.executable,str(review),'--checkpoint',str(checkpoint),'--checkpoint-sha256',sha(checkpoint)],check=True,capture_output=True,text=True,timeout=120)
print(r.stdout,end='')
