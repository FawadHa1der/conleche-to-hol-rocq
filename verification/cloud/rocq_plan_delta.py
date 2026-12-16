#!/usr/bin/env python3
"""Store small provisional plan changes and recover both original JSON files.

Use a committed plan and optionally one verified shared delta as the base.
No compiler dependencies or proof results are inferred here. The incremental driver still verifies
the selected sources, both coqdep reports and the compiler receipts.
"""
import argparse
import hashlib
import json
from pathlib import Path

from rocq_incremental import validate_plan


def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def provisional(data):
    plan = json.loads(data)
    if plan['proof_acceptance'] is not False or plan['full_port_complete'] is not False:
        raise ValueError('only provisional source plans supported')
    return plan


def unpack(base, change):
    if (change['schema'] != 'rocq_plan_delta_v1' or change['proof_acceptance'] is not False
            or change['full_port_complete'] is not False or digest(base) != change['base_sha256']):
        raise ValueError('wrong base or unsupported delta')
    plan = provisional(base)
    selected = plan['modules']
    selected.update(change['changed'])
    order, seen = [], set()

    def visit(name):
        if name not in seen:
            seen.add(name)
            for dep in selected[name]['imports']:
                visit(dep)
            order.append(name)

    for target in change['targets']:
        visit(target)
    if not set(change['changed']) <= seen:
        raise ValueError('change outside selection')
    plan.update(order=order, targets=change['targets'], module_count=len(order),
                modules={n: selected[n] for n in order})
    pins = {n: selected[n]['sha256'] for n in order}
    validate_plan(plan, pins)
    data = encode(plan), encode(pins)
    if (digest(data[0]), digest(data[1])) != (change['plan_sha256'], change['pins_sha256']):
        raise ValueError('plan or pins differ from original bytes')
    return data


def pack(base, plan, pins):
    original, revised = provisional(base), provisional(plan)
    changed = {n: row for n, row in revised['modules'].items()
               if row != original['modules'].get(n)}
    delta = dict(schema='rocq_plan_delta_v1', proof_acceptance=False, full_port_complete=False,
                 base_sha256=digest(base), plan_sha256=digest(plan), pins_sha256=digest(pins),
                 targets=revised['targets'], changed=changed)
    if unpack(base, delta) != (plan, pins):
        raise ValueError('lossy delta')
    return delta


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('pack', 'unpack'))
    parser.add_argument('base_plan', type=Path, help='Earlier full plan.json')
    parser.add_argument('directory', type=Path, help='Full plan.json and pins.json directory')
    parser.add_argument('delta', type=Path)
    parser.add_argument('--via', type=Path, help='One fixed shared delta to expand before this one')
    args = parser.parse_args()
    base = args.base_plan.read_bytes()
    if args.via is not None:
        # Validate both digests, pins and the complete graph of the common
        # prefix before using its plan as the byte-for-byte base. No search
        # for parent paths in the supplied data or unbounded delta chains.
        base, _ = unpack(base, json.loads(args.via.read_bytes()))
    plan, pins = args.directory / 'plan.json', args.directory / 'pins.json'
    if args.action == 'pack':
        delta = pack(base, plan.read_bytes(), pins.read_bytes())
        with args.delta.open('xb') as out:
            out.write(encode(delta))
    else:
        data = unpack(base, json.loads(args.delta.read_bytes()))
        args.directory.mkdir()
        for path, content in zip((plan, pins), data):
            with path.open('xb') as out:
                out.write(content)


if __name__ == '__main__':
    main()
