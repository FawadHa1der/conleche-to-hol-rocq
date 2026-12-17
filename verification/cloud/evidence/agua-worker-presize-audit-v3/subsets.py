"""Compare the saved source graphs. This alone gives no kernel result."""
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from rocq_incremental import closure_digest, need
from rocq_joint_review import shared_plan, provisional, read
from rocq_plan_delta import unpack, digest

EXPECTED = '907fd9f019da539aff299bffa064601d4f0a00437e74d1fb009348867dd5fc01'
BASES = ['agua-worker-call-audit-v1', 'agua-worker-rules-audit-v5', 'agua-worker-rule-histories-v1',
         'x64-rom-check-a-prefix-v2', 'agua-worker-pins-build-v3', 'agua-worker-presize-build-v2']


def compare(shared, base, current, earlier):
    previous = read(base / earlier / 'delta.json')
    doc, _ = unpack(shared, previous)
    plan = json.loads(doc)
    need(plan['targets'] and all(current['modules'][k] == row for k,row in plan['modules'].items()),
         'changed prerequisite')
    need(set(plan['targets']) <= set(current['targets']), 'missing root')
    old = read(base / earlier / 'driver-exit.json')
    need(old['exit_code'] == old['wait_status'] == 0, 'different exit')
    provisional(old, plan)
    return dict(build=earlier, driver_result_sha256=old['result_sha256'],
                modules=len(plan['modules']), targets=len(plan['targets']), plan_sha256=digest(doc))


if __name__ == '__main__':
    shared = shared_plan()
    doc, _ = unpack(shared, read(HERE / 'delta.json'))
    current = json.loads(doc)
    need(closure_digest(current['modules'], current['targets']) == EXPECTED
         and len(current['modules']) == 7664 and len(current['targets']) == 180, 'different selection')
    rows = [compare(shared, HERE.parent, current, n) for n in BASES]
    print(json.dumps(dict(subsets=rows, graph_sha256=EXPECTED, source_comparison_only=True,
                          proof_acceptance=False, full_port_complete=False), indent=2))
