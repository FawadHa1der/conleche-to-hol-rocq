set -euo pipefail
d=verification/cloud/evidence/rocq-staged-sources-v1
python3 -B - "$d" <<'PY'
import json,sys,hashlib
from pathlib import Path
d=Path(sys.argv[1])
raw=(d/'plan.json').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='f166955996697b86b344080d99886acd02a54440f91f13200c5cb7095680833e'
p=json.loads(raw)
trials=p['trials']
assert len(trials)==45 and set(trials)==set(p['archives'])
active=d.parent/'agua-worker-call-audit-v1'
launch=json.load(open(active/'launch-tool-return.json'))['arguments']['cmd'].split()
assert not {Path(a).name for a in launch}.intersection(trials)
total=0
for name,row in trials.items():
 e=d.parent/name
 a=json.load(open(e/'archive.json'))
 assert a['archive_sha256']==p['archives'][name] and a['base_sha256']==p['base']
 assert a['failed']>0 or a.get('resource_stop')
 assert (row['count']==a['reused'] and row['bytes']>0 and a['retained_bytes']>row['bytes'])
 total+=row['count']
print('All archived failures and resource stops matched',len(trials))
print('Selected staged files',total,'logical bytes',sum(r['bytes'] for r in trials.values()))
print('Current kernel selection and direct origins excluded')
print('proof_acceptance=false full_port_complete=false')
PY
