"""Cross-check the earlier name and type in the authenticated 65–110 run."""
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
import hol_knot_hoist_binding as h
from hol_knot_prelude import _encode_type

NAME = 'hol-linux-knot-65-110-v9'
REVIEW = 'd775b322fe72868d198c58700c7a61222982f52baf2eb07344ab9caf8e6f1cd1'
EARLIER = b'Source_indexed_env.SOURCE_INDEX_BUILD'
BASE = Path('/workspace/.proof-native') / NAME


def review():
    folder = HERE.parent / NAME
    checked = json.loads(h.order.check_file(folder / 'component-review.json', REVIEW, {}))
    h.require(checked['component_replay_accepted'] is True, 'not reviewed')
    run = json.loads(h.order.check_file(folder / 'checked-replay.json', checked['review_sha256'], {}))
    result = json.loads(h.order.check_file(BASE / 'knot-result.json', checked['result_sha256'], {}))
    log = Path(result['commands'][-1]['attempt']) / 'command.log'
    h.require(log.resolve(strict=True) == log and log.parents[2] == BASE
              and run['result_sha256'] == checked['result_sha256'], 'different predecessor')
    checksum = sha256()
    with log.open('rb') as source:
        rows = []
        for line in source:
            checksum.update(line)
            if line.startswith((b'KNOT_HEAD\t' + EARLIER + b'\t', b'KNOT_DECLARATION\t' + EARLIER + b'\t',
                                b'CLOUD_STAGE2_STATE_CONSTANT\tKNOT\t')):
                row = line.rstrip(b'\n').split(b'\t')
                if row[0] != b'CLOUD_STAGE2_STATE_CONSTANT' or bytes.fromhex(row[3].decode()).decode() in (h.NEW, h.OLD):
                    rows.append(row)
    h.require(checksum.hexdigest() == run['runtime_log_sha256'], 'wrong runtime')
    head, decl, const = rows
    h.require(head[:3] == [b'KNOT_HEAD', EARLIER, h.OLD.encode()] and len(head) == 4
              and decl[:4] == [b'KNOT_DECLARATION', EARLIER, b'0', b'0'] and len(decl) == 6
              and decl[4] == decl[5] and const[3:] == [h.OLD.encode().hex().encode(), _encode_type(h.ENV).hex().encode()],
              'wrong type, binding, hypothesis, free variable or term')
    return dict(review_sha256=REVIEW, log_sha256=checksum.hexdigest(), old_type=h.ENV,
                earlier_head=EARLIER.decode(), constant=h.OLD,
                declaration_sha256=sha256(bytes.fromhex(decl[4].decode())).hexdigest(),
                proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    print(json.dumps(review(), indent=2))
