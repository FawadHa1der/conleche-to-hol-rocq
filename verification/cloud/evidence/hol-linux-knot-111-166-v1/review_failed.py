"""Recheck an incomplete replay's command chain and exact failing receipt."""
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
import hol_evidence
from replay_hol_stage2 import RUNNER_SHA


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def review(build):
    result = json.loads((build / 'knot-result.json').read_bytes())
    assert result['status'] == 'incomplete' and result['exception']
    assert not result['full_port_complete'] and not result['proof_acceptance']
    assert not (build / 'knot-audit.json').exists()
    seen = {}
    commands = result['commands']
    for i, command in enumerate(commands):
        path = Path(command['attempt'])
        assert path.parent == build / 'evidence'
        receipt = json.loads((path / 'receipt.json').read_bytes())
        assert hol_evidence.command_record(command['label'], path, receipt) == command
        assert receipt['runner_sha256'] == RUNNER_SHA
        assert not receipt['proof_acceptance'] and not receipt['full_port_complete']
        assert receipt['cwd'] == str(build)
        assert sha(Path(receipt['executable']['path'])) == receipt['executable']['sha256']
        assert {'command.log','request.json','admission.json','samples.jsonl'} <= receipt['evidence_files'].keys()
        for name, digest in receipt['evidence_files'].items():
            assert Path(name).name == name and sha(path / name) == digest
        request = json.loads((path / 'request.json').read_bytes())
        for key in ('command', 'cwd', 'inputs', 'runner_sha256', 'executable', 'expected_outputs', 'policy'):
            assert request[key] == receipt[key]
        if i == 0:
            seen = dict(receipt['inputs'])
        assert receipt['inputs'] == seen
        if i == len(commands) - 1:
            assert receipt['status'] in ('command_failed','resource_stopped')
            assert receipt['failure'] and not receipt.get('outputs')
        else:
            assert receipt['status'] == 'command_passed_not_proof_accepted'
            assert receipt['exit_code'] == 0 and receipt['failure'] is None
            assert 'final-memory.json' in receipt['evidence_files']
            assert set(receipt['expected_outputs']) == receipt['outputs'].keys()
            assert not seen.keys() & receipt['outputs'].keys()
            seen.update(receipt['outputs'])
    assert seen == result['inputs']
    for name, digest in seen.items():
        previous = HERE / (Path(name).name + '.orig')
        p = previous if previous.exists() and Path(name).parent == HERE.parents[1] else Path(name)
        assert sha(p) == digest, name
    launch = json.loads((HERE / 'launch-tool-return.json').read_bytes())
    terminal = json.loads((HERE / 'terminal-tool-return.json').read_bytes())
    assert terminal['arguments']['session_id'] == launch['result']['session_id']
    assert terminal['result']['exit_code'] != 0
    print(json.dumps(dict(commands=len(commands), failed=command['label'], inputs=len(seen),
                          exit_code=receipt['exit_code'], status=receipt['status'],
                          receipt_sha256=command['receipt_sha256'], proof_acceptance=False,
                          full_port_complete=False), indent=2, sort_keys=True))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    review(Path(sys.argv[1]).resolve())
