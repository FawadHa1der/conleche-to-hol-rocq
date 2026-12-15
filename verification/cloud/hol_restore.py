"""Recheck the two historical remaining100 commands on a rebuilt Linux switch.

The old receipts remain immutable. Only their opam roots and install times can
use reconstructed historical bytes. New commands record the actual live files.
"""
import hashlib
import json
from pathlib import Path
import re
from types import FunctionType, SimpleNamespace

import replay_hol_stage2 as s2
from replay_hol_stage2 import checked_bytes, require, sha

PREFIX = Path('/workspace/.proof-native/opam/conleche-linux')
STATE = PREFIX / '.opam-switch/switch-state'
CHANGES = PREFIX / '.opam-switch/install/camlp-streams.changes'
HISTORICAL = {
    STATE: 'c59efd3eec41482a4a4ae04337deea627cc46ab08e74622f6cab66dfd8d89ed0',
    CHANGES: '48cf54bda4ede27efd3682c0fea9b0afd7ff9c07d823483ecf3046142719e08b',
}
RECEIPTS = (
    ('link', '76a2ce91b7c5cece22d00bb93e4a3fbab55e373d893178412a70e8df011a0f6d'),
    ('remaining100_replay', 'bd061be9baf0ab10c45fa26cfc47d8ea034eaefc0d68703511a3295d2d3adf17'),
)
STAGE2_SHA = '7f7256b799b4c0319e8c2f4580bc757daf33e16eea359b38d13766ce71b31af3'
INVENTORY_SHA = 'd84dda8a18059465e9424b3c8cd5acc0cb32756962ca1260806c7faab7302c25'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def old_bytes(export, state, changes):
    """Accept the recorded root list or the two additional explicit roots.

    Require the entire installed package list, the compiler list, and every
    package path and size. The only variable changelog fields are timestamps.
    """
    require(digest(export) == HISTORICAL[STATE], 'wrong historical switch export')
    extra = export.replace(b'  "ocaml-base-compiler.5.4.1"\n  "rocq-core.9.2.0"\n',
                           b'  "dune.3.23.1"\n  "ocaml-base-compiler.5.4.1"\n'
                           b'  "ocamlfind.1.9.8"\n  "rocq-core.9.2.0"\n')
    require(state in (export, extra), 'unexpected switch metadata')
    old, count = re.subn(rb'T[0-9]{10}(?:\.[0-9]{1,6})?(?="\})', b'T1796336315.26', changes)
    require(count == 22 and digest(old) == HISTORICAL[CHANGES], 'unexpected camlp-streams metadata')
    return {str(STATE): digest(export), str(CHANGES): digest(old)}


def live_metadata(cloud):
    inventory = cloud / 'linux-full-toolchain-inventory-v1.json'
    export = cloud / 'toolchain-logs/install-20261203T222302Z-tOahX6/switch.export'
    expected = json.loads(checked_bytes(inventory, INVENTORY_SHA))['sha256']
    installed = {str(p.relative_to(PREFIX)): sha(p) for directory in ('bin', 'lib')
                 for p in (PREFIX / directory).rglob('*') if p.is_file()}
    require(installed == expected and len(installed) == 9733, 'different Linux bin/lib payloads')
    for path in HISTORICAL:
        require(path.resolve(strict=True) == path and path.is_file(), 'aliased opam metadata')
    state, changes = STATE.read_bytes(), CHANGES.read_bytes()
    historical = old_bytes(export.read_bytes(), state, changes)
    live = {str(STATE): digest(state), str(CHANGES): digest(changes),
            str(export): HISTORICAL[STATE], str(inventory): INVENTORY_SHA}
    return historical, live


def historical_verifier(historical, seen):
    require(historical == {str(p): v for p, v in HISTORICAL.items()}, 'unexpected historical hashes')
    def verify(entry, runner, cache):
        key = (entry['label'], entry['receipt_sha256'])
        require(runner == s2.RUNNER_SHA and len(seen) < 2 and key == RECEIPTS[len(seen)],
                'unexpected historical command')
        # The dedicated historical cache contains authenticated old hashes.
        # Never pass it to checks on stage 3, the new replay, or its review.
        if not seen:
            require(not cache, 'nonempty initial cache')
            cache.update(historical)
        receipt = s2.hol_evidence.verify_command(entry, runner, cache)
        for path, expected in historical.items():
            require(receipt['inputs'].get(path) == expected and path not in receipt['outputs']
                    and path != receipt['executable']['path'], 'not a historical metadata input')
        seen.append(key)
        return receipt
    return verify


def prepare(build):
    """Use the original stage-2 planner, scoping metadata to two frozen checks."""
    require(sha(s2.__file__) == STAGE2_SHA, 'different stage 2 planner')
    evidence = s2.CLOUD / 'hol_evidence.py'
    require(Path(s2.hol_evidence.__file__).resolve() == evidence, 'different evidence module')
    checked_bytes(evidence, s2.PINS[evidence])
    historical, live = live_metadata(s2.CLOUD)
    seen = []
    verify = historical_verifier(historical, seen)

    # Only these private function instances use the adapter. No module globals
    # or on-disk controls are replaced. Keep the complete frozen replay recipe.
    origin = FunctionType(s2.origin.__code__, dict(vars(s2), hol_evidence=SimpleNamespace(verify_command=verify)))
    planner = FunctionType(s2.prepare.__code__, dict(vars(s2), origin=origin))
    result = planner(build)
    require(tuple(seen) == RECEIPTS, 'missing historical commands')
    inputs = result[2]
    live[str(Path(__file__).resolve())] = sha(__file__)
    for path, value in live.items():
        require(inputs.get(path, value) == value and sha(path) == value, 'changed restore input ' + path)
        inputs[path] = value
    return result
