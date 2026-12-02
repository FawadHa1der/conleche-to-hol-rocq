"""Read-only fixed accepted endpoint binding for no-argument boundary callers."""
from pathlib import Path
import hashlib,subprocess,sys
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
assert len(sys.argv)==1
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
review=L/'hol-native-static32-endpoint-review-v2.py'
checkpoint=L/'hol-native-static32-warm-attempt1-checkpoint.json'
assert sha(review)=='521b43f07d407eb8cd485a85e7ba2046d8abeb5a963af3c735d768db60c3707c'
assert sha(checkpoint)=='943659953099847df9351326fae33e1621436f9d36dc79c0772b508126b2f94e'
r=subprocess.run([sys.executable,str(review),'--checkpoint',str(checkpoint),'--checkpoint-sha256',sha(checkpoint)],check=True,capture_output=True,text=True,timeout=120)
print(r.stdout,end='')
