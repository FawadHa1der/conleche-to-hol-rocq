"""Check the focused diagnostics against their live or restored inputs."""
from functools import lru_cache
import gzip
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = Path('/workspace/.proof-native/hol-batch-next')
CLOUD = HERE.parents[1]
CASES = {"major-119-a":"command_failed","major-119-b":"command_failed","major-119-c":"command_passed_not_proof_accepted"}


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
    launch = read(HERE / (case + '.launch.json'))
    terminal = read(HERE / (case + '.terminal.json'))
    assert launch['result']['session_id'] == terminal['arguments']['session_id']
    output = (HERE / (case + '.log')).read_text().splitlines()
    paths = [Path(line) for line in output if line.startswith(str(ROOT / 'tmp'))]
    assert len(paths) == 1
    build = paths[0]
    assert build.parent == ROOT and build.name.startswith('tmp')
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
    if trial['case'] == '119-independent' and not passed and observed:
        assert trial['direct_dependencies'] == [[], [], [1], [], [4], [3, 5], [2, 6], [], [2, 7, 8]]
        setup = marks[:-19]
        assert observed[:len(setup)] == setup[:len(observed)]
        if len(observed) > len(setup):
            proven = set()
            pos = len(setup)
            for idx, (tag, prior) in enumerate(zip(trial['events'][-9:], trial['direct_dependencies'], strict=True), 1):
                if pos == len(observed):
                    break
                if not set(prior) <= proven:
                    assert observed[pos] == 'B113_BLOCKED ' + tag
                    blocked.append(idx)
                    pos += 1
                    continue
                assert observed[pos] == 'B113_TRY ' + tag
                pos += 1
                if pos == len(observed):
                    break
                if observed[pos] == 'B113_OK ' + tag:
                    proven.add(idx)
                else:
                    assert observed[pos].startswith('B113_FAIL ' + tag + ' ')
                    failures.append(idx)
                pos += 1
            assert pos == len(observed)
    else:
        assert observed == marks[:len(observed)]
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
