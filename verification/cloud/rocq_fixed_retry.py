#!/usr/bin/env python3
"""Replan a fixed-graph Rocq retry from a pinned provisional plan.

Hash every selected source. Parse only changed sources, and refuse any
change to dependency structure. The resulting plan and pins still require
the ordinary coqdep, receipt and kernel checks. No objects are consulted.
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


def fixed_graph(previous, plan_sha256, changed, root=ROOT, extra_roots=()):
    if digest(previous) != plan_sha256:
        raise ValueError('different original plan')
    graph = provisional(previous)
    if graph.get('schema') != 1 or previous != encode(graph):
        raise ValueError('expected a canonical provisional source plan')
    entries = graph['modules']
    pins = {key: row['sha256'] for key, row in entries.items()}
    order, _, _ = validate_plan(graph, pins)
    edits = set(changed)
    if len(edits) != len(changed) or not edits <= entries.keys():
        raise ValueError('duplicate or unknown changed source')
    sources = index_sources(root, extra_roots)
    for name in order:
        row = entries[name]
        path = sources.get(name)
        if path is None:
            raise ValueError('missing source: ' + name)
        stable = str(path.relative_to(root)) if path.is_relative_to(root) else str(path)
        if stable != row['path']:
            raise ValueError('different source path: ' + name)
        value = digest(path.read_bytes())
        if (value != pins[name]) != (name in edits):
            raise ValueError('source change set mismatch: ' + name)
        if name in edits:
            if imports(path) != row['imports']:
                raise ValueError('imports changed, run the full planner: ' + name)
            if value != digest(path.read_bytes()):
                raise ValueError('source changed during parsing: ' + name)
            row['sha256'] = pins[name] = value
    validate_plan(graph, pins)
    return encode(graph), encode(pins)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('previous', type=Path, help='Full source plan of the previous attempt')
    parser.add_argument('base', type=Path, help='Base source plan used to encode the retry')
    parser.add_argument('delta', type=Path, help='New file for the provisional delta')
    parser.add_argument('--plan-sha256', required=True, help='Reviewed digest of previous')
    parser.add_argument('--changed', action='append', required=True, help='Module name, repeat per edit')
    parser.add_argument('--via', type=Path, help='Optional shared source delta')
    parser.add_argument('--extra-root', type=Path, action='append', default=[])
    args = parser.parse_args()
    plan, pins = fixed_graph(args.previous.read_bytes(), args.plan_sha256, args.changed,
                             extra_roots=args.extra_root)
    base = args.base.read_bytes()
    if args.via:
        base, _ = unpack(base, json.loads(args.via.read_bytes()))
    # pack round-trips both canonical files and checks order and reachability.
    data = pack(base, plan, pins)
    with args.delta.open('xb') as stream:
        stream.write(encode(data))
    print(json.dumps(dict(plan_sha256=digest(plan), pins_sha256=digest(pins),
                          source_hashes=len(json.loads(pins)), reparsed=sorted(args.changed),
                          proof_acceptance=False, full_port_complete=False), sort_keys=True))


if __name__ == '__main__':
    main()
