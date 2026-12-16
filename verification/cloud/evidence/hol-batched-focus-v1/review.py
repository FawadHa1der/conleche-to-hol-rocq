"""Check the focused diagnostics against their live or restored inputs."""
from functools import lru_cache
import gzip
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = Path('/workspace/.proof-native/hol-speed-next')
CLOUD = HERE.parents[1]
CASES = {
    "joint-a": "resource_stopped",
    "joint-b": "compile_failed",
    "joint-c": "resource_stopped",
    "joint-d": "resource_stopped",
    "joint-e": "command_failed",
    "joint-f": "resource_stopped",
    "joint-g": "command_passed_not_proof_accepted"
}


def read(path):
    return json.loads(path.read_bytes())


@lru_cache(None)
def sha(path):
    # Pin the exact extension used to generate this trial. The receipt
    # still supplies the required digest for the uncompressed bytes.
    if Path(path) == CLOUD / 'hol_knot_wildcards.py':
        snapshot = HERE.parent / 'hol-batched-focus-v1/hol_knot_wildcards.py.gz'
        return hashlib.sha256(gzip.decompress(snapshot.read_bytes())).hexdigest()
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
    compiler_failure = expected == 'compile_failed'
    assert len(attempts) == (1 if compiler_failure else 2)
    statuses = ['command_failed'] if compiler_failure else ['command_passed_not_proof_accepted', expected]
    previous = {}
    for path, status in zip(attempts, statuses, strict=True):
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
    if compiler_failure:
        assert r['failure'] and any('Parse error:' in line for line in lines)
        assert not any(line.startswith('B113_') for line in lines)
        return dict(build=build.name, receipts=1, inputs=len(r['inputs']), status=expected,
                    elapsed_seconds=r['elapsed_seconds'], completed=0)
    marks = ['B113_' + op + ' ' + tag for tag in trial['events'] for op in ('TRY', 'OK')]
    marks.append('B113_END')
    observed = [line for line in lines if line.startswith('B113_')]
    assert (observed == marks) == passed
    failures = []
    blocked = []
    assert trial['independent'] and trial['trace']
    assert trial['case'] == 'all' and len(trial['targets']) == 40
    assert len(trial['events']) == 687 and trial['prerequisite_proofs'] == 191
    slots = trial['diagnostic_slots']
    edges = {
     '128':((),(),(),(),('128_2',),('128_5',),(),('128_1','128_3','128_4','128_6','128_7')),
     '129':((),('128_1',),('128_8','129_2'),(),(),()),
     '130':((),(),('129_3',),('130_2','130_3'),('130_2','130_3'),(),('130_2','130_3','130_6'),
          ('129_6','130_1','130_2','130_3','130_4','130_5','130_7')),
     '131':((),(),('129_5','130_2','130_8','131_1','131_2'),(),
          ('130_2','130_8','131_1','131_4'),('131_5',)),
     '132':((),(),('128_2','132_2')),
     '133':((),(),(),(),('133_4',),(),('133_1','133_2','133_3','133_5','133_6'),
          ('133_2','133_3','133_6'),('133_2','133_7','133_8'))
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
