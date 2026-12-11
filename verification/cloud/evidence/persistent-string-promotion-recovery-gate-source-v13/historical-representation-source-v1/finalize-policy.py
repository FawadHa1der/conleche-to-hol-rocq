from pathlib import Path
import hashlib,json
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1')
p=H/'fixed-policy.pending-v2.json';raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()=='3110d89acc91c967020184500bbadba97d7ef17c6a9645e5ed052968ec870141'
policy=json.loads(raw);assert policy['G7']['verifier_source']is None
v=H/'stream-verifier/stream_verifier.py';expected='4885f3d5528ffae7a1d2df19ec4b14270977c63fe1e24911ee72ba8f35127f48';assert hashlib.sha256(v.read_bytes()).hexdigest()==expected
policy['G7']['verifier_source']={'path':str(v),'sha256':expected}
out=(json.dumps(policy,sort_keys=True,indent=2)+'\n').encode()
with(H/'fixed-policy.json').open('xb')as f:f.write(out)
print(json.dumps({'path':str(H/'fixed-policy.json'),'sha256':hashlib.sha256(out).hexdigest(),'bytes':len(out),'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
