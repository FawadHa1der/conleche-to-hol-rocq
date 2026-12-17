"""Offline integrity check. Does not extract drafts or start a proof."""
from pathlib import Path
from hashlib import sha256
import json
import shlex
import tarfile

here = Path(__file__).resolve().parent
archive = here / 'drafts.tar.gz'
if sha256(archive.read_bytes()).hexdigest() != 'dd831a1b110686c46a5c189535f02cf09b61d0dad942f610f10dcbd662d5178f':
    raise ValueError('different archive')
expected = json.loads((here/'drafts.json').read_bytes())['files']
observed = {}
with tarfile.open(archive, 'r:gz') as stream:
    for m in stream:
        p = Path(m.name)
        if p.is_absolute() or '..' in p.parts or not (m.isdir() or m.isfile()):
            raise ValueError(m.name)
        if m.isdir():
            continue
        if m.name in observed:
            raise ValueError('duplicate member')
        data = stream.extractfile(m).read()
        observed[m.name] = dict(bytes=len(data), sha256=sha256(data).hexdigest())
if observed != expected or len(observed) != 47:
    raise ValueError('file inventory')
cmd = shlex.split((here/'hol-command.txt').read_text())
if len(cmd) != 40 or cmd[0] != 'exec' or cmd[4:6] != [
        'verification/cloud/hol_split_long_exit.py', 'verification/cloud/hol_knot_split_long.py'
        ] or cmd[-3:] != ['--last', '1350', '--execute']:
    raise ValueError('HOL launch shape')
for k in range(9):
    folder = here.parent / Path(cmd[9 + 3*k]).name
    receipt = folder / ('component-review.json' if k == 0 else 'driver-exit.json')
    if json.loads(receipt.read_bytes())['result_sha256'] != cmd[10 + 3*k]:
        raise ValueError(receipt)
if sha256((folder/'component-review.json').read_bytes()).hexdigest() != cmd[-4]:
    raise ValueError('history review')
print('47 draft files matched. Nine HOL result references and row 1128 review matched.')
print('No proof job run. proof_acceptance=false full_port_complete=false')
