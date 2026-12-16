"""Check the two buffered compiler results and compare both target closures."""
import hashlib
import json
from pathlib import Path

here = Path(__file__).resolve().parent
parent = Path('/workspace/.proof-native')
current = parent / here.name
previous = parent / 'agua-loaded-startup-v3'

def load(path):
    return json.loads(path.read_bytes())

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def selection(build):
    data = load(build/'source-plan.json')
    seen = set()
    work = list(data['targets'])
    while work:
        name = work.pop()
        if name not in seen:
            seen.add(name)
            work.extend(data['modules'][name]['imports'])
    assert data['full_port_complete'] is False and data['proof_acceptance'] is False
    assert seen == set(data['modules']) == set(load(build/'coqdep.json')['order'])
    return data

old = selection(previous)
new = selection(current)
assert (len(old['targets']), len(new['targets'])) == (12, 9)
assert old['modules'].keys() == new['modules'].keys()
assert len(new['modules']) == 3826
assert [n for n in new['modules'] if new['modules'][n] != old['modules'][n]] == ['AguaLPendingScratchPool']
assert all(old['modules'][n]['imports']==m['imports'] for n,m in new['modules'].items())
print('12 to 9 targets, same',len(new['modules']),'modules and',
      sum(len(m['imports']) for m in new['modules'].values()), 'imports')
order = load(current/'coqdep.json')['order']
for name in ['AguaLELFBufferedOutput', 'AguaLELFBufferedAssumptions']:
    marker = load(current/'compiled'/(name+'.json'))
    assert marker['kind'] == 'compiled' and marker['receipt_sha256'] == sha(marker['receipt'])
    receipt = load(Path(marker['receipt']))
    assert receipt['exit_code'] == 0 and receipt['status'] == 'command_passed_not_proof_accepted'
    assert receipt['command'][-1] == name+'.v'
    assert receipt['outputs'] == {str(current/(name+'.vo')):marker['object_sha256']}
    assert not receipt['full_port_complete'] and not receipt['proof_acceptance']
    for path,digest in (receipt['inputs'] | receipt['outputs']).items():
        assert sha(path) == digest
    attempt = Path(marker['receipt']).parent
    for key,digest in receipt['evidence_files'].items():
        assert key == Path(key).name and sha(attempt/key) == digest
    log = (attempt/'command.log').read_text()
    assert 'Closed under the global context' in log and 'Axioms:' not in log
    print(name, order.index(name)+1, round(receipt['elapsed_seconds'],3), 's, closed under global context')
print('compile_only=true full_port_complete=false')
