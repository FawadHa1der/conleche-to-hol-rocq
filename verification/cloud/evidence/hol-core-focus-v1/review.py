"""Check the focused diagnostics against their live or restored inputs."""
from functools import lru_cache
import gzip
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = Path('/workspace/.proof-native/hol-123-next')
CLOUD = HERE.parents[1]
CASES = {'core-a': 'resource_stopped', 'core-b': 'resource_stopped',
         'core-c': 'resource_stopped',
         'core-d': 'command_failed',
         'core-e': 'command_passed_not_proof_accepted'}


def read(path):
    return json.loads(path.read_bytes())


@lru_cache(None)
def sha(path):
    # Pin the exact extension used to generate this trial. The receipt
    # still supplies the required digest for the uncompressed bytes.
    if Path(path) == CLOUD / 'hol_knot_extension.py':
        return hashlib.sha256(gzip.decompress((HERE / 'hol_knot_extension.py.gz').read_bytes())).hexdigest()
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def review(case, expected):
    root = ROOT
    launch = read(HERE / (case + '.launch.json'))
    terminal = read(HERE / (case + '.terminal.json'))
    assert launch['result']['session_id'] == terminal['arguments']['session_id']
    output = (HERE / (case + '.log')).read_text().splitlines()
    paths = [Path(line) for line in output if line.startswith(str(root / 'tmp'))]
    assert len(paths) == 1
    build = paths[0]
    assert build.parent == root and build.name.startswith('tmp')
    trial = read(build / 'trial.json')
    attempts = sorted((build / 'evidence').glob('*/receipt.json'))
    assert len(attempts) == 2
    previous = {}
    for path, status in zip(attempts, ['command_passed_not_proof_accepted', expected]):
        r = read(path)
        assert r['status'] == status and r['cwd'] == str(build)
        assert not (r['full_port_complete'] or r['proof_acceptance'])
        assert r['runner_sha256'] == sha(CLOUD / 'linux_job.py')
        assert r['executable']['sha256'] == sha(r['executable']['path'])
        request = read(path.with_name('request.json'))
        for key in ('command','cwd','inputs','runner_sha256','executable','expected_outputs','policy'):
            assert request[key] == r[key]
        assert {'samples.jsonl','request.json','command.log','admission.json'} <= r['evidence_files'].keys()
        for name, digest in r['evidence_files'].items():
            assert Path(name).name == name and sha(path.with_name(name)) == digest
        if previous:
            assert r['inputs'] == previous
        assert str(build / 'trial.json') in r['inputs']
        previous = r['inputs'] | r.get('outputs', {})
        for name, digest in previous.items():
            assert sha(name) == digest, name
    assert not trial['full_port_complete'] and not trial['proof_acceptance']
    passed = expected == 'command_passed_not_proof_accepted'
    assert (terminal['result']['exit_code'] == 0) == passed == (r['exit_code'] == 0)
    lines = attempts[-1].with_name('command.log').read_text(errors='replace').splitlines()
    marks = ['B113_' + op + ' ' + tag for tag in trial['events'] for op in ('TRY', 'OK')]
    marks.append('B113_END')
    observed = [line for line in lines if line.startswith('B113_')]
    assert (observed == marks) == passed
    failures = []
    blocked = []
    assert trial['case'] == 'all' and trial['independent'] and trial['trace']
    assert len(trial['events']) == 701 and len(trial['targets']) == 24
    assert trial['prerequisite_proofs'] == 224
    slots = trial['diagnostic_slots']
    edges = {
        '123': ((),('123_1',),('123_2',)),
        '124': ((),('124_1',),(),('123_2','123_3','124_3'),('124_4',)),
        '125': ((),(),('125_1',),('125_2',),('125_3','125_4'),('125_5',),('125_4',),('125_6','125_7'),('125_8',)),
        '126': (('124_2',),(),('125_4',),('125_4',),('125_4','126_2'),(),
        ('124_5','125_6','125_8','126_1','126_3','126_4','126_5','126_6')),
    }
    deps = {row + '_' + str(i): prior for row, seq in edges.items() for i, prior in enumerate(seq,1)}
    assert {i for u,i in slots.values()} == set(deps) and len(slots) == len(deps)
    assert {u+'.'+k for k,(u,i) in slots.items()} == set(trial['targets'])
    seen, proven = set(), set()
    pos = 0
    for tag in trial['events']:
        if pos == len(observed):
            break
        key = tag.split(':')[-1]
        slot = None
        if key in slots:
            unit, slot = slots[key]
            assert tag.startswith(unit + ':') and slot not in seen
            assert set(deps[slot]) <= seen
            seen.add(slot)
            if not set(deps[slot]) <= proven:
                assert observed[pos] == 'B113_BLOCKED ' + tag
                blocked.append(slot)
                pos += 1
                continue
        assert observed[pos] == 'B113_TRY ' + tag
        pos += 1
        if pos == len(observed):
            break
        if observed[pos] == 'B113_OK ' + tag:
            if slot:
                proven.add(slot)
        else:
            assert slot and observed[pos].startswith('B113_FAIL ' + tag + ' ')
            failures.append(slot)
        pos += 1
    if passed:
        assert proven == set(deps)
        assert observed[pos:] == ['B113_END']
    else:
        assert pos == len(observed)
    if expected == 'resource_stopped':
        assert r['failure'] == 'RuntimeError: wall time cap'
    return dict(build=build.name, receipts=len(attempts), inputs=len(r['inputs']),
                elapsed_seconds=r['elapsed_seconds'], status=expected,
                completed=sum(s.startswith('B113_OK ') for s in observed),
                failed=failures, blocked=blocked, last=observed[-1] if observed else None, selected_targets=len(trial['targets']))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    report = {k: review(k,v) for k,v in CASES.items()}
    print(json.dumps(dict(trials=report, distinct_files=sha.cache_info().currsize,
                          proof_acceptance=False, full_port_complete=False), indent=2))
