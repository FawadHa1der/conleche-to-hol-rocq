"""Check the two grouped compiler queries at their recorded build paths."""
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
BUILD = Path('/workspace/.proof-native') / HERE.name


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def review(name, expected):
    marker = json.loads((BUILD / 'compiled' / (name + '.json')).read_bytes())
    source = BUILD / (name + '.v')
    receipt = Path(marker['receipt'])
    assert marker['kind'] == 'compiled' and marker['module'] == name
    assert digest(receipt) == marker['receipt_sha256']
    row = json.loads(receipt.read_bytes())
    assert row['status'] == 'command_passed_not_proof_accepted' and row['exit_code'] == 0
    assert row['command'][-1] == source.name
    assert digest(source) == row['inputs'][str(source)] == marker['source_sha256']
    log = receipt.with_name('command.log')
    assert digest(log) == row['evidence_files'][log.name]
    script = source.read_bytes()
    match = re.search(rb'Print Assumptions\s+([\w.\s]+)\.\s*\Z', script)
    assert match and script.count(b'Print Assumptions') == 1
    names = match[1].decode().split()
    assert len(names) == len(set(names)) == expected
    assert all(re.fullmatch(r'\w+\.\w+', item) for item in names)
    output = log.read_text().splitlines()
    assert output[-2] == 'Closed under the global context'
    assert output[-1].startswith(f'Chars {match.start()} - {script.rindex(b".")+1} [Print~Assumptions')
    assert all(line.startswith('Chars ') for line in output[:-2])
    return dict(module=name, claims=names, source_sha256=digest(source),
                receipt_sha256=digest(receipt), log_sha256=digest(log),
                closure=output[-2], timing=output[-1])


groups = [review('AguaLELFRequestAssumptions', 21), review('AguaLELFMainReturn', 4)]
assert len({n for g in groups for n in g['claims']}) == 25
print(json.dumps(dict(groups=groups, full_port_complete=False, proof_acceptance=False,
                      recursive_kernel_checked=False), indent=2))
