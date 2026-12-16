"""Verify the completed prefix in a private staging directory without invoking Rocq."""
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
import restore_rocq_origins as recovery

INDEX = 'c41bdc764945e1c36baac672ce7a8ec0e86071c66f32b63a721e3312254546ba'


def check_prefix(stage):
    order = recovery.restore_batches(stage, HERE.name, index_sha=INDEX)
    folder = stage / HERE.name
    plan = json.loads((folder / 'source-plan.json').read_bytes())
    objects = {}
    for name in order:
        marker = recovery.driver_marker(folder, name)
        source = plan['modules'][name]
        recovery.check(marker['source_sha256'] == source['sha256'] == recovery.sha(folder / (name+'.v')), name)
        digest = recovery.sha(folder / (name+'.vo'))
        recovery.check(marker['object_sha256'] == digest, name)
        recovery.check(marker['dependencies'] == {
            dep: {'object_sha256': objects[dep]} for dep in source['imports']
        }, name)
        objects[name] = digest
    print(json.dumps(dict(modules=len(order), full_port_complete=False, proof_acceptance=False,
                          recursive_kernel_checked=False)))


if __name__ == '__main__':
    with TemporaryDirectory() as tmp:
        check_prefix(Path(tmp))
