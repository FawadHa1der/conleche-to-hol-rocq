"""Read-only fixed accepted endpoint binding for no-argument boundary callers."""
from pathlib import Path
import hashlib,subprocess,sys
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
assert len(sys.argv)==1
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
review=L/'hol-native-checked-parts56-endpoint-review-v1.py'
checkpoint=L/'hol-native-checked-parts56-warm-attempt2-checkpoint.json'
assert sha(review)=='e261abb1d17d82a7d0ff01a5eb2e34558ac53024967496f2cbcbbc30dee637b0'
assert sha(checkpoint)=='052d77acd182d932559abcbf8f24467dea85f1f1887ae43c397d423f9fb3f197'
r=subprocess.run([sys.executable,str(review),'--checkpoint',str(checkpoint),'--checkpoint-sha256',sha(checkpoint)],check=True,capture_output=True,text=True,timeout=120)
print(r.stdout,end='')
