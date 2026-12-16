"""Check the nine supervised diagnostics against their live or restored inputs."""
from functools import lru_cache
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = Path('/workspace/.proof-native/hol-beyond-110/future')
CLOUD = HERE.parents[1]
CASES = {
    'whnf-114-a': 'command_failed', 'whnf-114-b': 'command_failed',
    'whnf-114-c': 'command_passed_not_proof_accepted',
    'whnf-body-114-d': 'command_failed', 'whnf-body-114-e': 'command_failed',
    'whnf-body-114-f': 'command_passed_not_proof_accepted',
    'compare-115-116-a': 'command_failed', 'compare-115-116-b': 'command_failed',
    'compare-115-116-c': 'resource_stopped',
}


def read(path):
    return json.loads(path.read_bytes())


@lru_cache(None)
def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def review(case, expected):
    launch = read(HERE / (case + '.launch.json'))
    terminal = read(HERE / (case + '.terminal.json'))
    assert launch['result']['session_id'] == terminal['arguments']['session_id']
    output = (HERE / (case + '.log')).read_text().splitlines()
    build = Path(output[1])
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
            # The runner has since adopted the checked trial. Its original
            # bytes are preserved with the failed full replay.
            old = HERE.parent / 'hol-linux-knot-111-166-v2' / 'hol_knot_extension.py.orig'
            source = old if Path(name) == CLOUD / 'hol_knot_extension.py' else name
            assert sha(source) == digest, name
    assert not trial['full_port_complete'] and not trial['proof_acceptance']
    passed = expected == 'command_passed_not_proof_accepted'
    assert (terminal['result']['exit_code'] == 0) == passed == (r['exit_code'] == 0)
    lines = attempts[-1].with_name('command.log').read_text(errors='replace').splitlines()
    marks = ['B113_' + op + ' ' + tag for tag in trial['events'] for op in ('TRY', 'OK')]
    marks.append('B113_END')
    observed = [line for line in lines if line.startswith('B113_')]
    assert observed and observed == marks[:len(observed)]
    assert (observed == marks) == passed
    if expected == 'resource_stopped':
        assert r['failure'] == 'RuntimeError: wall time cap'
    return dict(build=build.name, receipts=len(attempts), inputs=len(r['inputs']),
                elapsed_seconds=r['elapsed_seconds'], status=expected,
                completed=sum(s.startswith('B113_OK ') for s in observed),
                last=observed[-1], selected_targets=len(trial['targets']))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    report = {k: review(k,v) for k,v in CASES.items()}
    print(json.dumps(dict(trials=report, distinct_files=sha.cache_info().currsize,
                          proof_acceptance=False, full_port_complete=False), indent=2))
