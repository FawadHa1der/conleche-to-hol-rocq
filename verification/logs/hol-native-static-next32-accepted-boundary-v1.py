"""Read-only fixed accepted endpoint binding for no-argument boundary callers."""
from pathlib import Path
import hashlib,subprocess,sys
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
assert len(sys.argv)==1
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
review=L/'hol-native-static-next32-endpoint-review-v1.py'
checkpoint=L/'hol-native-static-next32-warm-attempt1-checkpoint.json'
assert sha(review)=='97c0bca2c9568dafbcb33ee89b4a4c8ee44d88649bea1a198bd897ada3ac5c1c'
assert sha(checkpoint)=='a120ae0556741e4b08e783ae949fffd53b31c911d4bd88e16f1eaef1a29c2be4'
r=subprocess.run([sys.executable,str(review),'--checkpoint',str(checkpoint),'--checkpoint-sha256',sha(checkpoint)],check=True,capture_output=True,text=True,timeout=120)
print(r.stdout,end='')
