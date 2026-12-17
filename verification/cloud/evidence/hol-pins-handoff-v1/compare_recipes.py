"""Optional read-only preflight comparing the old and relocated recipes.

Run from the repository root after installing the reviewed pin driver.
This check launches no proof job and never writes a result file.
"""
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path('verification/cloud').resolve(strict=True)))
import hol_knot_pins as pins

prior = Path('/workspace/.proof-native/hol-linux-knot-65-110-v9')
old = (prior,'a3eb0eed1d24e52fc251588e99aacf10ea75001143276c0e506bf526ea64efd9')
root = Path(sys.argv[1]).resolve(strict=True)
build = root.parent / 'hol-pins-parity-preview'
pins.require(not build.exists(), 'expected unused preview path')
sys.setrecursionlimit(10000)
one = pins.ext.prepare(root,166,old)
two = pins.ext.prepare(build,166,old)
pins.require(pins.relocate(one[1],root,build) == two[1], 'changed command requests')
pins.require(one[:1] == two[:1] and one[2:5] == two[2:5] and one[6:] == two[6:],
             'changed source, bootstrap, inputs or registry')
pins.require((one[5] - {root}) | {build} == two[5], 'changed search path')
print(json.dumps(dict(identical=True,jobs=len(two[1]),inputs=len(two[3]),files=len(two[2]),
                      proof_job_run=False,proof_acceptance=False,full_port_complete=False)))
