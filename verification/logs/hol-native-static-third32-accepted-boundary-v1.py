"""Read-only fixed accepted endpoint binding for no-argument boundary callers."""
from pathlib import Path
import hashlib,subprocess,sys
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
assert len(sys.argv)==1
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
review=L/'hol-native-static-third32-endpoint-review-v1.py'
checkpoint=L/'hol-native-static-third32-warm-attempt1-checkpoint.json'
assert sha(review)=='e14770a9f56c749ab95793b5c9ec0aecfc2e6c7e2b308b63976c98fb4e59aad5'
assert sha(checkpoint)=='7f772bfbb7a36ed9d49ff80787e34f54684e845ffc61bc0e6d18f6250159fd19'
r=subprocess.run([sys.executable,str(review),'--checkpoint',str(checkpoint),'--checkpoint-sha256',sha(checkpoint)],check=True,capture_output=True,text=True,timeout=120)
print(r.stdout,end='')
