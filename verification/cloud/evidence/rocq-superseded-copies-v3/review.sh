set -euo pipefail
python3 -B - <<'PY'
import json,hashlib
from pathlib import Path
e=Path('verification/cloud/evidence')
p=e/'rocq-superseded-copies-v3/index.json'
raw=p.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='561e743301a4a37a4131ba4613c2dba8456ea7b027c17d9490dbf9db9dfdb139'
s=json.loads(raw)
assert not s['full_port_complete'] and not s['proof_acceptance'] and s['audit']=='agua-worker-reader-audit-v1'
assert len(s['copies'])==len(s['archives'])==7 and set(s['archives'])==set(s['copies'])
assert len(s['times'])==5
for name,rows in s['copies'].items():
 print(name,len(rows),sum(x[-1] for x in rows.values()))
 assert all(n.endswith('.vo') for n in rows)
 for run in ('agua-worker-nstr-entry-v1','agua-worker-call-audit-v1'):
  assert name not in (e/run/'launch-tool-return.json').read_text().split('--build')[-1]
  assert name not in {Path(a).name for a in json.loads((e/run/'launch-tool-return.json').read_bytes())['arguments']['cmd'].split()}
 assert name not in json.loads((e/'rocq-staged-sources-v1/plan.json').read_bytes())['trials']
print(sum(map(len,s['copies'].values())),sum(x[-1] for r in s['copies'].values() for x in r.values()))
PY
