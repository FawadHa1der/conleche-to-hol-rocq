"""Replay the archived diagnostic accounting without running any OCaml code."""
from pathlib import Path
from hashlib import sha256
import json
import tarfile


HERE = Path(__file__).resolve().parent
SCRATCH = Path('/workspace/.proof-native/hol-beyond-110')
CACHE = {}
EXPECTED = (453, 462, 464, 464, 474, 474, 475, 475, 479)


def digest(data):
    return sha256(data).hexdigest()


def files(name):
    path = HERE / (name + '.tar.gz')
    h, key = Path(str(path) + '.sha256').read_text().split()
    assert Path(key).name == path.name and digest(path.read_bytes()) == h
    result = {}
    with tarfile.open(path) as archive:
        for item in archive:
            assert not Path(item.name).is_absolute() and '..' not in Path(item.name).parts
            if item.isdir():
                continue
            assert item.isfile() and item.name not in result
            result[item.name] = archive.extractfile(item).read()
    return result


def check_file(path, pins, subset):
    if path in subset:
        assert digest(subset[path]) == pins[path], path
        return
    if path not in CACHE:
        CACHE[path] = digest(Path(path).read_bytes())
    assert CACHE[path] == pins[path], path


def review(letter, count):
    name = 'cache-111-113-' + letter
    launch = json.loads((HERE / (name + '.launch.json')).read_bytes())
    terminal = json.loads((HERE / (name + '.terminal.json')).read_bytes())
    assert launch['result']['session_id'] == terminal['arguments']['session_id']
    assert terminal['result']['exit_code'] == 1
    log = (HERE / (name + '.log')).read_text().splitlines()
    root = Path(log[1])
    assert root.parent == SCRATCH
    inputs = files(name)
    assert all(Path(p).parts[0] == root.name for p in inputs)
    trial = json.loads(inputs[root.name + '/trial.json'])
    assert len(trial['events']) == 482 and len(trial['targets']) == 23
    assert not trial['proof_acceptance'] and not trial['full_port_complete']
    assert len(trial.get('wildcard_edits', [])) == (4 if letter >= 'c' else 0)
    data = {str(SCRATCH / k): v for k, v in inputs.items()}
    tools = files('pre-wildcard-tools')
    for key, content in tools.items():
        if key.endswith('.orig'):
            if key.startswith('diagnose_') and letter >= 'c':
                continue
            data[str(HERE.parents[1] / key[:-5])] = content
        else:
            data[str(SCRATCH / key)] = content
    data.update({str(SCRATCH / k): v for k, v in files('candidates-d-i').items()})
    receipts = sorted(p for p in data if p.endswith('/receipt.json'))
    assert len(receipts) == 2
    compiler, runtime = [json.loads(data[k]) for k in receipts]
    assert compiler['status'] == 'command_passed_not_proof_accepted' and compiler['exit_code'] == 0
    assert len(compiler['outputs']) == 15 and len(compiler['inputs']) == (1606 if letter == 'a' else 1609)
    assert compiler['inputs'] | compiler['outputs'] == runtime['inputs']
    assert runtime['command'][-1] == str(root / 'diagnose.byte')
    for path in runtime['inputs']:
        check_file(path, runtime['inputs'], data)
    for i, receipt in enumerate((compiler, runtime)):
        parent = Path(receipts[i]).parent
        assert receipt['cwd'] == str(root) and log[2+i] == receipt['status'] + ' ' + str(parent)
        assert not receipt['proof_acceptance'] and not receipt['full_port_complete']
        for path, h in receipt['evidence_files'].items():
            assert digest(data[str(parent / path)]) == h
    if letter in 'cd':
        assert runtime['status'] == 'resource_stopped' and runtime['failure'] == 'RuntimeError: wall time cap'
        assert runtime['elapsed_seconds'] >= runtime['policy']['timeout_seconds'] == 120
    else:
        assert runtime['status'] == 'command_failed' and runtime['exit_code'] == 2
    trace = data[str(Path(receipts[1]).parent / 'command.log')].decode().splitlines()
    markers = [s for s in trace if s.startswith('B113_')]
    expected = ['B113_' + op + ' ' + key for key in trial['events'] for op in ('TRY', 'OK')]
    assert markers == expected[:count*2+1] and markers[-1] in log[4]
    return dict(trial=letter, completed=count, last=markers[-1], status=runtime['status'],
                receipt_sha256=digest(data[receipts[1]]), inputs=len(runtime['inputs']))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    print(json.dumps(dict(trials=[review(c, n) for c, n in zip('abcdefghi', EXPECTED)],
                          proof_acceptance=False, full_port_complete=False), indent=2))
