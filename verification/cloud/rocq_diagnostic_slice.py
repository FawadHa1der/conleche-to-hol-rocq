#!/usr/bin/env python3
"""Select changed Rocq targets independent of expensive imports for compile-only retries.

Always plan the full target list first. A deferred module and every transitive
importer stay in the full plan. No compiled objects or proof results are inferred.
"""
import argparse
from pathlib import Path

from rocq_dependencies import plan
from rocq_incremental import validate_plan
from rocq_plan_delta import encode, pack, provisional


def checked(data):
    graph = provisional(data)
    validate_plan(graph, {n: row['sha256'] for n, row in graph['modules'].items()})
    return graph


def select(previous, current, defer):
    """Use topological order to propagate both changes and deferrals."""
    old = checked(previous)['modules']
    graph = checked(current)
    entries = graph['modules']
    blocked = set(defer)
    if not blocked or not blocked <= entries.keys():
        raise ValueError('expected at least one known module to defer')
    changed = set()
    for name in graph['order']:
        row = entries[name]
        deps = row['imports']
        if blocked.intersection(deps):
            blocked.add(name)
        if (name not in old or row['sha256'] != old[name]['sha256']
                or deps != old[name]['imports'] or changed.intersection(deps)):
            changed.add(name)
    local = changed - blocked
    if not local:
        raise ValueError('no independent changes')
    imported = {dep for name in local for dep in entries[name]['imports']}
    return sorted(local - imported), sorted(changed & blocked)


def diagnostic(previous, targets, defer, **locations):
    full = plan(targets, **locations)
    roots, later = select(previous, encode(full), defer)
    small = plan(roots, **locations)
    if any(row != full['modules'][name] for name, row in small['modules'].items()):
        raise ValueError('sources changed during selection')
    checked(encode(small))
    return full, small, later


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('previous', type=Path, help='Earlier full source plan for comparison')
    parser.add_argument('base', type=Path, help='Committed full plan used for delta encoding')
    parser.add_argument('delta', type=Path, help='New diagnostic delta')
    parser.add_argument('--target', action='append', required=True, help='Full target, repeat in order')
    parser.add_argument('--defer', action='append', required=True)
    parser.add_argument('--extra-root', action='append', default=[], type=Path)
    args = parser.parse_args()
    full, small, later = diagnostic(args.previous.read_bytes(), args.target, args.defer,
                                    extra_roots=args.extra_root)
    pins = {n: row['sha256'] for n, row in small['modules'].items()}
    delta = pack(args.base.read_bytes(), encode(small), encode(pins))
    with args.delta.open('xb') as out:
        out.write(encode(delta))
    for label, graph in [('full', full), ('diagnostic', small)]:
        count = sum(len(e['imports']) for e in graph['modules'].values())
        print(label, graph['module_count'], 'modules,', count, 'imports')
    print('Selected roots', *small['targets'])
    print('Deferred changes', *later)


if __name__ == '__main__':
    main()
