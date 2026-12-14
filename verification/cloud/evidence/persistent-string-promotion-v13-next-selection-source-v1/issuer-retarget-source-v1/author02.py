"""Add explicit future output directory exclusions before selecting the source."""
import ast,hashlib
from pathlib import Path
O=Path(__file__).parent.resolve();raw=(O/'build.draft01.py').read_bytes();assert hashlib.sha256(raw).hexdigest()=='4acdb05336df31c0208a820ab0c9946979b35c6eca1ef543643bd5e716f59064'
s=raw.decode();old="need(root_ref['path']==REVIEW and peer_ref['path']!=REVIEW and not peer_ref['path'].startswith(LAUNCH+'/')and not peer_ref['path'].startswith(CAPTURE+'/')and peer_ref['path']not in report['runtime_checked_files']and peer_ref['path']!=REQUEST,'review paths separate from issuer/request/source outputs')"
new="future_dirs={LAUNCH,CAPTURE,E+'/persistent-string-promotion-boundary-preparation-v11',E+'/persistent-string-promotion-boundary-bindings-v10'}\n need(root_ref['path']==REVIEW and peer_ref['path']not in future_dirs|{REVIEW,REQUEST}and not any(peer_ref['path'].startswith(p+'/')for p in future_dirs)and peer_ref['path']not in report['runtime_checked_files'],'review paths separate from issuer/request/source outputs')"
assert s.count(old)==1;s=s.replace(old,new);ast.parse(s)
with(O/'build.draft02.py').open('xb')as f:f.write(s.encode())
print({'sha256':hashlib.sha256(s.encode()).hexdigest(),'bytes':len(s.encode())})
