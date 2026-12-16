"""Check that grouping changed no statement, tactic, name or import."""
from pathlib import Path
import sys
import hashlib
import json
import re

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1]))
from rocq_plan_delta import unpack

def plan(folder):
    base = (here.parent / 'agua-elf-print-request-v1/plan.json').read_bytes()
    raw = unpack(base, json.loads((folder/'delta.json').read_bytes()))[0]
    return json.loads(raw)['modules']

old = here.parent/'agua-guards-and-map-v2'
build = Path('/workspace/.proof-native') / old.name
before, after = plan(old), plan(here)
assert before.keys() == after.keys()
assert all(before[k]['imports'] == after[k]['imports'] for k in before)
changed = {n for n in before if before[n] != after[n]}
assert 'X64MainMapFlags' in changed
names = []
for name in sorted(changed-{'X64MainMapFlags'}):
    original = (build/(name+'.v')).read_bytes()
    current = (here.parents[3]/after[name]['path']).read_bytes()
    assert hashlib.sha256(original).hexdigest() == before[name]['sha256']
    assert hashlib.sha256(current).hexdigest() == after[name]['sha256']
    roots = re.findall(rb'^Print Assumptions ([A-Za-z0-9_.]+)\.$', original, re.M)
    assert len(roots) > 1 and len(roots) == original.count(b'Print Assumptions')
    tail = b''.join(b'Print Assumptions '+r+b'.\n' for r in roots)
    assert original.endswith(tail)
    assert original[:-len(tail)] + b'Print Assumptions\n  ' + b'\n  '.join(roots)+b'.\n' == current
    print(name, *[r.decode() for r in roots])
    names.extend(roots)
assert len(changed) == 14 and len(names) == 41
print(len(names), 'names retained in', len(changed)-1, 'queries. No proof credit.')
