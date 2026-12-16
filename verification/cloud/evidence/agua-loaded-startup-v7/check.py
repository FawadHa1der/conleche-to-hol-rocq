"""Check the diagnostic outcome and grouped worker assumption reports."""
import hashlib
import json
from pathlib import Path

here = Path(__file__).resolve().parent
parent = Path('/workspace/.proof-native')
current = parent / here.name
previous = parent / 'agua-loaded-startup-v6'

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
assert old['modules'].keys() == new['modules'].keys()
assert len(new['modules']) == 3826 and sum(len(row['imports']) for row in new['modules'].values()) == 46832
assert set(old['targets']) == set(new['targets'])
assert {n for n in new['modules'] if old['modules'][n] != new['modules'][n]} == {
    'AguaLPendingPinRows', 'AguaLPendingSliceRows'}
order = load(current/'coqdep.json')['order']
results = load(current/'result.json')
stop = 'AguaLPendingSliceRows'
failed = results['failed_modules']
assert results['status'] == 'failed' and not results['recursive_kernel_checked']
timecap = load(Path(failed[stop]['receipt']))
assert timecap['status'] == 'resource_stopped' and timecap['failure'] == 'RuntimeError: wall time cap'
later = [n for n in results['compiled_modules'] if order.index(n) > order.index(stop)]
print(len(later),'successful fresh compiles after timeout')
assert len(later) > 0 and not (set(results['blocked_modules']) & set(later))
print('compiler outcome',len(results['reused_modules']),'reused',len(results['compiled_modules']),'new',
      len(failed),'failed',len(results['blocked_modules']),'blocked')
for name in ['AguaLPendingIwPass', 'AguaLPendingPinRows', 'AguaLPendingGraphConflict',
             'AguaLPendingGraphAssumptions', 'AguaLPendingIwAssumptions']:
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
    if name.endswith('Assumptions'):
        key = ('AguaLPendingGraphConflict.closed_history_impossible' if 'Graph' in name
               else 'AguaLPendingIwPass.forwarded')
        text = (current/(name+'.v')).read_text()
        assert key in text.split('Print Assumptions')[1]
        assert 'Closed under the global context' in log and 'Axioms:' not in log
    print(name, order.index(name)+1, round(receipt['elapsed_seconds'],3), 's, closed under global context' if name.endswith('Assumptions') else 's, compiled')
print('compile_only=true full_port_complete=false')
