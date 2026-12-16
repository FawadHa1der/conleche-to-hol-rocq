#!/usr/bin/env python3
"""Forecast Linux Rocq receipt reuse for a plan or packed delta. Read-only, no proof credit."""
import argparse
from collections import Counter, defaultdict
import json
import os
from pathlib import Path
import sys

sys.dont_write_bytecode = True
import rocq_incremental as inc
import rocq_plan_delta as delta


def read_plan(path, base=None, pins=None):
    """Use the existing delta verifier in memory, without unpacking into a build."""
    raw = path.read_bytes()
    document = delta.provisional(raw)
    packed = document.get('schema') == 'rocq_plan_delta_v1'
    inc.need(packed == (base is not None), 'provide --base-plan exactly for a packed delta')
    if packed:
        raw, encoded = delta.unpack(base.read_bytes(), document)
        document, expected = json.loads(raw), json.loads(encoded)
    else:
        expected = {n: e['sha256'] for n, e in document['modules'].items()}
    inc.validate_plan(document, json.loads(pins.read_bytes()) if pins else expected)
    return document, delta.digest(raw)


def minimal_roots(entries, targets):
    """Maximal requested targets are the unique minimal subset with the same closure."""
    dependencies = inc.closure(entries, [d for n in targets for d in entries[n]['imports']])
    roots = [n for n in targets if n not in dependencies]
    inc.need(inc.closure(entries, roots) == inc.closure(entries, targets), 'root coverage mismatch')
    return roots


def source_files(entries, order, root, extra):
    allowed = [p.resolve(strict=True) for p in (root, *extra)]
    files = {}
    for name in order:
        entry = entries[name]
        path = (root / entry['path']).resolve(strict=True)
        inc.need(any(path.is_relative_to(r) for r in allowed), 'source outside allowed roots: ' + name)
        inc.need(inc.sha(path) == entry['sha256'], 'selected source changed: ' + name)
        files[name] = path
    return files


def inventory(prefix):
    for name in ('COQPATH', 'ROCQPATH', 'OCAMLPARAM', 'OCAMLRUNPARAM'):
        inc.need(not os.environ.get(name), 'unsupported ambient override: ' + name)
    prefix = prefix.resolve(strict=True)
    runtime = inc.runtime_paths(prefix)
    inc.need(all(Path(p).is_dir() for p in runtime.values()), 'missing pinned runtime directory')
    tools = {name: inc.sha(prefix / 'bin' / name) for name in ('coqc', 'coqchk', 'coqdep', 'ocamlc')}
    libraries = inc.fresh.libraries(prefix)
    inc.need(libraries, 'empty toolchain inventory')
    return tools, libraries, runtime


def check_profile(profile, entries, targets):
    inc.need(profile in ('main', 'agua', 'agua-elf', *inc.TRACED_PROFILES), 'unsupported profile')
    inc.validate_profile(profile, entries, targets)
    roots = minimal_roots(entries, targets)
    try:
        inc.validate_profile(profile, entries, roots)
    except RuntimeError:
        # A frozen target set is a driver requirement even if the union is unchanged.
        return roots, targets
    return roots, roots


def possible_origins(origins, name, entry):
    """Source-level filter only. A marker by itself never establishes reuse."""
    matches = []
    for directory in origins.directories:
        _, plan = origins.context(directory)
        old = plan['modules'].get(name)
        if (old and old['sha256'] == entry['sha256'] and old['imports'] == entry['imports']
                and (directory / 'compiled' / (name + '.json')).is_file()):
            matches.append(str(directory))
    return matches


def select(entries, order, origins):
    """Never fabricate the hash of a module that would have to be compiled first."""
    chosen, pending = {}, {}
    for name in order:
        entry = entries[name]
        unavailable = [d for d in entry['imports'] if d not in chosen]
        if unavailable:
            # The driver cannot call select until these predecessors compile. Without
            # a matching source marker the dependent will necessarily be fresh too.
            sources = possible_origins(origins, name, entry)
            reason = 'dependency_output_unknown' if sources else 'no_source_marker'
            pending[name] = {'reason': reason, 'unknown_inputs': unavailable,
                             **({'unverified_origins': sources} if sources else {})}
            continue
        deps = {d: chosen[d]['object_sha256'] for d in entry['imports']}
        try:
            hit = origins.select(name, entry, deps)
        except (OSError, RuntimeError, ValueError, TypeError, KeyError) as exc:
            raise RuntimeError(f'{name}: rejected origin evidence: {exc}') from exc
        if hit is None:
            pending[name] = {'reason': 'no_selectable_receipt', 'unknown_inputs': []}
            continue
        origin = Path(hit['object']).parent
        inc.need(origin in origins.directories and hit['dependencies'] == deps,
                 'inconsistent origin result: ' + name)
        chosen[name] = {'origin': str(origin), 'object_sha256': hit['object_sha256'],
                        'receipt_sha256': hit['original_compile_receipt']['receipt_sha256']}
    return chosen, pending


def summarize(entries, targets, order, pending, chosen):
    counts, owners = [], defaultdict(list)
    prior = set()
    pending_set = set(pending)
    conditional = {n for n, r in pending.items() if r['reason'] == 'dependency_output_unknown'}
    for name in targets:
        reach = inc.closure(entries, [name])
        work = reach & pending_set
        for n in work:
            owners[n].append(name)
        extra = work - prior
        suppliers = Counter(chosen[n]['origin'] for n in reach if n in chosen)
        counts.append({'target': name, 'modules': len(reach),
                       'origins': dict(sorted(suppliers.items())),
                       'selectable': len(reach) - len(work),
                       'compile_budget': len(work),
                       'conditional': len(work & conditional),
                       'extra_in_order': len(extra),
                       'extra_conditional': len(extra & conditional)})
        prior.update(work)
    inc.need(prior == pending_set, 'uncovered modules')
    unique = Counter(v[0] for v in owners.values() if len(v) == 1)
    for row in counts:
        row['unique_to_target'] = unique[row['target']]
    # Group once by owning targets instead of repeating large work sets per root.
    groups = defaultdict(list)
    for n in order:
        if n in owners:
            groups[tuple(owners[n])].append(n)
    return counts, [{'targets': list(ts), 'modules': names} for ts, names in groups.items()]


def forecast(plan, origins, profile, requested=(), extra=(), root=None, details=False):
    inc.need(all(plan.get(k) is False for k in inc.FLAGS), 'expected provisional plan')
    pins = {n: e['sha256'] for n, e in plan['modules'].items()}
    order, entries, targets = inc.validate_plan(plan, pins)
    if requested:
        inc.need(len(requested) == len(set(requested)) and set(requested) <= set(entries),
                 'duplicate or unknown requested target')
        targets = list(requested)
    roots, allowed = check_profile(profile, entries, targets)
    selection = inc.closure(entries, targets)
    order = [n for n in order if n in selection]
    root = root or inc.fresh.ROOT
    files = source_files(entries, order, root, extra)
    inc.need(len(set(origins.directories)) == len(origins.directories), 'duplicate origin')
    chosen, pending = select(entries, order, origins)
    rows, groups = summarize(entries, targets, order, pending, chosen)
    donors = Counter(r['origin'] for r in chosen.values())
    active = [str(p) for p in origins.directories if donors[str(p)]]
    unknown = {p for r in pending.values() for p in r.get('unverified_origins', [])}
    unused = [str(p) for p in origins.directories if not donors[str(p)]]
    demand = [n for n in roots if n in pending]
    inc.need(inc.closure(entries, demand) & set(pending) == set(pending), 'pending roots incomplete')
    by_reason = Counter(r['reason'] for r in pending.values())
    inc.need(len(chosen) + len(pending) == len(order), 'incomplete accounting')
    origins.recheck()
    inc.need(all(inc.sha(files[n]) == pins[n] for n in order), 'selected sources changed during forecast')
    return {
        'schema': 'rocq_reuse_forecast_v1',
        'scope': 'Read-only selection with known inputs. Fresh outputs may unlock conditional descendants.',
        'profile': profile, 'modules': len(order), 'selectable': len(chosen),
        'compile_budget': len(pending),
        'definite_compile_if_reached': len(pending) - by_reason['dependency_output_unknown'],
        'conditional': by_reason['dependency_output_unknown'],
        'shared_new': sum(len(g['modules']) for g in groups if len(g['targets']) > 1),
        'minimal_roots': roots, 'profile_roots': allowed,
        'graph_roots_with_work': demand,
        'targets': rows, 'new_by_target_set': groups, 'pending': pending,
        'active_origins': {p: donors[p] for p in active},
        'conditional_only_origins': [p for p in unused if p in unknown],
        'redundant_origins_in_order': [p for p in unused if p not in unknown],
        'origin_priority': [str(p) for p in origins.directories],
        'origin_files_hashed': len(origins.hashes),
        **({'selected': chosen} if details else {}),
        'proof_job_run': False, 'recursive_kernel_checked': False, **inc.FLAGS,
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--plan', type=Path, required=True, help='Full source plan or packed delta')
    parser.add_argument('--base-plan', type=Path, help='Exact full base plan for a delta')
    parser.add_argument('--source-pins', type=Path, help='Optional independent pin file')
    parser.add_argument('--source-root', action='append', default=[], type=Path)
    parser.add_argument('--prefix', type=Path, required=True, help='Installed Linux toolchain prefix')
    parser.add_argument('--origin', action='append', type=Path, default=[],
                        help='Repeat in intended driver order')
    parser.add_argument('--profile', required=True, choices=('main', 'agua', 'agua-elf', *inc.TRACED_PROFILES))
    parser.add_argument('--target', action='append', default=[],
                        help='Analyze just these modules and their prerequisites')
    parser.add_argument('--details', action='store_true', help='Include per-module object and receipt digests')
    args = parser.parse_args(argv)
    try:
        plan, digest = read_plan(args.plan, args.base_plan, args.source_pins)
        tools = inventory(args.prefix)
        origins = inc.Origins(args.origin, *tools)
        result = forecast(plan, origins, args.profile, args.target, args.source_root, details=args.details)
        inc.need(inventory(args.prefix) == tools, 'toolchain changed during forecast')
        inc.need(read_plan(args.plan, args.base_plan, args.source_pins) == (plan, digest),
                 'plan or pins changed during forecast')
        result['plan_sha256'] = digest
    except (OSError, RuntimeError, ValueError, KeyError, TypeError, AttributeError) as exc:
        parser.exit(2, f'forecast rejected: {exc}\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
