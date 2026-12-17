#!/usr/bin/env python3
"""Replan a Rocq retry from a pinned provisional plan.

By default the graph is fixed. Explicit --target arguments select a new
closure, including new imports. Hash all selected files and parse each new
or explicitly changed one. Both coqdep reports, compiler receipts and the
recursive kernel check are still required. No objects are consulted.
"""
import argparse
import json
from pathlib import Path

from rocq_dependencies import ROOT, imports
from rocq_incremental import validate_plan
from rocq_plan_delta import digest, encode, pack, provisional, unpack


def index_sources(root, extra_roots):
    """Mirror the full planner's search order and reject conflicting copies."""
    sources = {}
    for folder in (root / 'rocq', root / 'verification/x64/generated', *extra_roots):
        for path in folder.rglob('*.v'):
            previous = sources.setdefault(path.stem, path)
            if previous != path and previous.read_bytes() != path.read_bytes():
                raise ValueError(f'conflicting duplicate module: {path.stem}')
    return sources


def replan(previous, plan_sha256, changed, root=ROOT, extra_roots=(), *, targets=None):
    if digest(previous) != plan_sha256:
        raise ValueError('different original plan')
    graph = provisional(previous)
    if graph.get('schema') != 1 or previous != encode(graph):
        raise ValueError('expected a canonical provisional source plan')
    entries = graph['modules']
    pins = {key: row['sha256'] for key, row in entries.items()}
    validate_plan(graph, pins)
    edits = set(changed)
    if len(edits) != len(changed) or not edits <= entries.keys():
        raise ValueError('duplicate or unknown changed source')
    sources = index_sources(root, extra_roots)
    selected, order, visiting = {}, [], set()

    def visit(name):
        if name in selected:
            return
        if name in visiting:
            raise ValueError('dependency cycle: ' + name)
        visiting.add(name)
        row = entries.get(name)
        path = sources.get(name)
        if path is None:
            raise ValueError('missing source: ' + name)
        stable = str(path.relative_to(root)) if path.is_relative_to(root) else str(path)
        if row is not None and stable != row['path']:
            raise ValueError('different source path: ' + name)
        value = digest(path.read_bytes())
        if row is not None and (value != pins[name]) != (name in edits):
            raise ValueError('source change set mismatch: ' + name)
        if row is None or name in edits:
            deps = imports(path)
            if targets is None and (row is None or deps != row['imports']):
                raise ValueError('imports changed, run the full planner: ' + name)
            if value != digest(path.read_bytes()):
                raise ValueError('source changed during parsing: ' + name)
            row = {'path': stable, 'sha256': value, 'imports': deps}
        for dep in row['imports']:
            visit(dep)
        visiting.remove(name)
        selected[name] = row
        order.append(name)

    roots = graph['targets'] if targets is None else list(targets)
    for target in roots:
        visit(target)
    if not edits <= selected.keys():
        raise ValueError('changed source outside selection')
    if targets is None and order != graph['order']:
        raise ValueError('different fixed traversal')
    graph.update(targets=roots, modules=selected, order=order, module_count=len(order))
    pins = {name: row['sha256'] for name, row in selected.items()}
    validate_plan(graph, pins)
    return encode(graph), encode(pins)


def fixed_graph(previous, plan_sha256, changed, root=ROOT, extra_roots=()):
    return replan(previous, plan_sha256, changed, root, extra_roots)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('previous', type=Path, help='Full source plan of the previous attempt')
    parser.add_argument('base', type=Path, help='Base source plan used to encode the retry')
    parser.add_argument('delta', type=Path, help='New file for the provisional delta')
    parser.add_argument('--plan-sha256', required=True, help='Reviewed digest of previous')
    parser.add_argument('--changed', action='append', default=[], help='Edited existing module, repeat per edit')
    parser.add_argument('--target', action='append', help='Recompute closure of these ordered targets')
    parser.add_argument('--via', type=Path, help='Optional shared source delta')
    parser.add_argument('--extra-root', type=Path, action='append', default=[])
    args = parser.parse_args()
    if not args.changed and not args.target:
        parser.error('supply --changed or --target')
    previous = args.previous.read_bytes()
    plan, pins = replan(previous, args.plan_sha256, args.changed,
                        extra_roots=args.extra_root, targets=args.target)
    base = args.base.read_bytes()
    if args.via:
        base, _ = unpack(base, json.loads(args.via.read_bytes()))
    # pack round-trips both canonical files and checks order and reachability.
    data = pack(base, plan, pins)
    with args.delta.open('xb') as stream:
        stream.write(encode(data))
    selected = json.loads(pins)
    parsed = (selected.keys() - json.loads(previous)['modules'].keys()) | set(args.changed)
    print(json.dumps(dict(plan_sha256=digest(plan), pins_sha256=digest(pins),
                          source_hashes=len(selected), reparsed=sorted(parsed),
                          proof_acceptance=False, full_port_complete=False), sort_keys=True))


if __name__ == '__main__':
    main()
