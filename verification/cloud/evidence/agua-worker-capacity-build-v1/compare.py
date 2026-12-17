"""Compare both source selections, the proposed command and the larger audit graph."""
import json
from pathlib import Path
import sys
import time

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1]))
from rocq_dependencies import plan
from rocq_fixed_retry import replan
from rocq_incremental import closure, need, validate_profile
from rocq_joint_review import BASE, EVIDENCE, FLAGS, pinned, project, shared_plan
from rocq_plan_delta import digest, encode, unpack

selections = ['agua-worker-rule-recursor-v1', 'x64-rom-capacity-prefix-v1']
plans = ['0f9f62ef8569829ce10f90cf221048b2b2462a63925cb5a6f73e3ad943ce998b',
         '9235f0ae9f3bfd3bb258fb3b3ab2890fbb971ad2cf38118bc28feae3a8c97382']
previous = 'agua-worker-eq-audit-v1'
original_sha = '5a663d063717244bf883f5fc8d9b78e874e2297d0b791531dcdefda7089f6bf7'
fresh = [
    "AguaLPendingRuleRecursor",
    "X64CapNumericCall",
    "X64CapNumericSeries",
    "X64CapNumericGroups",
    "X64CapNumericGuards",
    "X64CapNumericReturn",
    "X64DriverNumericCapacity",
    "X64AlignedCapacityAssumptions"
]
roots = [EVIDENCE / 'name-promotion-control-f7-independent-source-v2/generated-source-snapshots',
         BASE / 'linux-generated', BASE / 'checker-byte-groups-v1', BASE / 'checker-link-segments-v3']


def check_subset(old, new, *, standalone=False):
    """Preserve every name, location, source, direct import and target, including order."""
    original, combined = old['modules'], new['modules']
    need(all(combined[n] == row for n, row in original.items()), 'dependency changed')
    need(closure(combined, old['targets']) == original.keys(), 'closure changed')
    # Shared imports can already have been visited from the first group.
    # Reconstruct each original traversal from just its ordered targets.
    order, seen = [], set()

    def visit(name):
        if name not in seen:
            seen.add(name)
            for child in combined[name]['imports']:
                visit(child)
            order.append(name)

    for target in old['targets']:
        visit(target)
    need(order == old['order'], 'different reconstructed traversal')
    for key in (('targets',) if standalone else ('targets', 'order')):
        wanted = set(old[key])
        need([n for n in new[key] if n in wanted] == old[key], 'changed ' + key)


def check(phase):
    spec = pinned((EVIDENCE / previous / 'origins.json').read_bytes(), original_sha)
    origins = [row['name'] for row in spec['origins']]
    prior = project(origins)
    need(digest(prior.delta) == spec['delta'], 'previous audit')
    before = project(origins[-2:])
    proposed = project(selections)
    new = proposed.plan
    shared = shared_plan()
    need([r['plan_sha256'] for r in proposed.info['origins']] == plans, 'different source selections')
    for n in selections:
        check_subset(project([n]).plan, new, standalone=True)
    check_subset(before.plan, new)
    old_plan, _ = unpack(shared, json.loads(before.delta))
    start = time.monotonic()
    raw, pins = replan(old_plan, digest(old_plan), [], extra_roots=roots, targets=new['targets'])
    middle = time.monotonic()
    full = plan(new['targets'], extra_roots=roots)
    end = time.monotonic()
    need((raw, pins) == unpack(shared, json.loads(proposed.delta))
         == (encode(full), encode({n:r['sha256'] for n,r in full['modules'].items()})),
         'independent traversal or pins differ')
    need(new['modules'].keys()-before.plan['modules'].keys() == set(fresh)
         and len(new['targets']) == 55 and len(new['order']) == 6681, 'wrong compiler extension')
    if phase == '--stage':
        with (here / 'delta.json').open('xb') as out:
            out.write(proposed.delta)
    need((here / 'delta.json').read_bytes() == proposed.delta, 'different compiler delta')
    joint = project(origins[:-2] + [here.name])
    separate = project(origins[:-2] + selections)
    check_subset(prior.plan, joint.plan)
    validate_profile(spec['profile'], joint.plan['modules'], prior.plan['targets'])
    need(joint.delta == separate.delta and joint.plan == separate.plan
         and joint.info['targets'] == 170 and joint.info['modules'] == 7642
         and joint.info['kernel_inputs'] == 15292, 'different kernel inputs')
    fields = ('targets', 'modules', 'imports', 'delta', 'plan_sha256', 'source_pins_sha256', 'closure_sha256')
    summary = lambda x: {k:x.info[k] for k in fields}
    return dict(selections=selections, compiler_origins=origins[-2:],
                both_standalone=sum(r['modules'] for r in proposed.info['origins']),
                shared_modules=sum(r['modules'] for r in proposed.info['origins']) - len(new['modules']),
                full_seconds=round(end-middle, 4), incremental_seconds=round(middle-start, 4),
                compiler=summary(proposed), previous_kernel_plan=summary(prior),
                proposed_kernel_plan=summary(joint), fresh=fresh, **FLAGS)


if __name__ == '__main__':
    need(sys.argv[1:] in ([], ['--stage']), 'expected --stage or no options')
    print(json.dumps(check(sys.argv[1] if len(sys.argv) > 1 else None), indent=2))
