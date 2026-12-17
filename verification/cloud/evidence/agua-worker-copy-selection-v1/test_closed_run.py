"""Exercise only the receipt inspector on an already reviewed older run.

This test does not run the prover or attribute the earlier audit to new sources.
"""
from pathlib import Path
import json
import sys
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from rocq_incremental import sha, validate_plan
from closed_run import check_closed_run


def read(p):
    return json.loads(p.read_bytes())


class EarlierRun(unittest.TestCase):
    def test_prior_receipt(self):
        folder = HERE.parent / 'agua-worker-reader-audit-v1'
        native = Path('/workspace/.proof-native')
        build = native / folder.name
        result = build / 'result.json'
        self.assertEqual(sha(result), '74ba9ede0e7a5465f5b7dae03bf893aa511ae6b5a12821686cd785668a17d509')
        attempt = Path(read(result)['kernel_receipt']['receipt']).parent
        identity = read(build / 'identity.json')
        order, entries, _ = validate_plan(read(build / 'source-plan.json'), read(build / 'source-pins.json'))
        controls = list(identity['helper_snapshots']) + [
            str(build / f) for f in ('source-plan.json', 'source-pins.json', 'identity.json')]
        args = [folder, build, attempt / 'request.json', controls, native / 'opam/conleche-linux',
                order, entries, read(build / 'coqdep.json'), read(build / 'dependency-adjacency.json'),
                read(attempt / 'request.json'), read(attempt / 'admission.json'), identity,
                read(folder / 'launch-tool-return.json')]
        wait = read(folder / 'driver-exit.json')
        check_closed_run(*args, wait)
        with self.assertRaisesRegex(RuntimeError, 'driver wait status'):
            check_closed_run(*args, dict(wait, wait_status=256))


if __name__ == '__main__':
    unittest.main()
