"""Independent source-only BFS for the exact selected zero-precompile closures.

Uses the frozen header parser, but neither Catalog nor the context resolver.
Reads only explicit source/control paths; never constructs an artifact registry.
This is a source calculation, not a runtime auditor or compilation test.
"""
from pathlib import Path
from collections import Counter, deque
import fcntl
import hashlib
import json
import os
import subprocess
import sys
import tomllib
import types

sys.dont_write_bytecode = True
BASE = Path('/workspace/conleche-to-hol-rocq/verification/cloud')


def forbidden(*args, **kwargs):
    raise AssertionError('outside independent source-only graph scope')


for module, name in [(subprocess, 'Popen'), (subprocess, 'run'),
                     (subprocess, 'check_output'), (os, 'fork'),
                     (os, 'system'), (fcntl, 'flock')]:
    setattr(module, name, forbidden)


def read_pin(path, sha):
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == sha, str(path)
    return raw


raw = read_pin(BASE / 'native_helper_artifact_contract_v2.py',
               '18bfac8d55c5d6bcacc35a387d743f16f82f7c84addf5a4995002d4fee081133')
HEADER = types.ModuleType('independent_context_header_only')
sys.modules[HEADER.__name__] = HEADER
exec(compile(raw, str(BASE / 'native_helper_artifact_contract_v2.py'), 'exec'), HEADER.__dict__)
HEADER.Catalog = forbidden
HEADER.artifact_registry = forbidden
plan = json.loads(read_pin(BASE / 'native-helper-build-transition-source-plan-v1.json',
                          'e793785913b20e63a24bfc11f158649bc6ffbbf7f59b9753d9a90b023bf635d6'))
ledger = json.loads(read_pin(BASE / 'evidence/native-helper-context-source-v1/calculation-reviewed-candidate.json',
                            'ee2db94c2c47dc082fe310ce6167a8f180deebe3a11a6a058134bcdd4f63cf74'))
metadata = {
    'conleche': ('con-leche', 'con-leche', 'f088528b30af5e866ad998f6f78a4257b84cae267aa738c2b17aa9bf3a647c36'),
    'conagua': ('con-agua', 'con-agua', 'fdcb61b9a5433c409e8b70871ca791206855c9e514c558bd93ec33aae3e38e1b'),
    'kraken': ('con-agua/.lake/packages/Kraken', 'kraken', '0d235d72f627ee4a6913f2b8f7c7cc501fe44e09b3c25a95ed8ed4ca95db96cb'),
}
data = {}
for key, (rel, label, sha) in metadata.items():
    inventory = json.loads(read_pin(BASE / 'evidence/native-staging-v1' / (label + '-source-inventory.json'), sha))
    root = Path('/workspace/.proof-native/native-builds/v1') / rel
    config = tomllib.loads(read_pin(root / 'lakefile.toml', inventory['lakefile.toml']).decode())
    data[key] = (root, inventory, config)


def matches(glob, name):
    if glob.endswith('.*'):
        return name == glob[:-2] or name.startswith(glob[:-2] + '.')
    if glob.endswith('.+'):
        return name.startswith(glob[:-2] + '.')
    return name == glob


def owns(library, name):
    roots = library.get('roots', [library['name']])
    globs = library.get('globs', roots)
    return any(matches(g, name) for g in globs) or any(
        (name == r or name.startswith(r + '.')) and any(matches(g, r) for g in globs)
        for r in roots)


def source_dir(library):
    return '' if library.get('srcDir', '.') == '.' else library['srcDir']


results = []
for workspace in ledger['workspaces']:
    keys = ['conleche'] if workspace['phase_pair'][0] == 'S1' else ['conagua', 'kraken']
    phase = next(p for p in plan['phase_templates'] if p['state'] == workspace['phase_pair'][0])
    package = phase['project']
    queue, visited, edges, nonlocals, targets, glob_seeds = deque(), {}, [], set(), [], []

    def named(name):
        providers = []
        for key in keys:
            libraries = [lib for lib in data[key][2]['lean_lib'] if owns(lib, name)]
            if libraries:
                lib = libraries[-1]
                providers.append((key, name, 'library', lib['name'], source_dir(lib)))
        assert len(providers) <= 1, (name, providers)
        return providers[0] if providers else None

    for name in phase['target_names']:
        config = data[package][2]
        executables = [e for e in config.get('lean_exe', []) if e['name'] == name]
        libraries = [lib for lib in config['lean_lib'] if lib['name'] == name]
        if executables:
            exe = executables[-1]
            targets.append([package, 'executable', name])
            queue.append((package, exe.get('root', name), 'executable', name, ''))
        elif libraries:
            lib = libraries[-1]
            targets.append([package, 'library', name])
            prefix = source_dir(lib)
            prefix = prefix + '/' if prefix else ''
            for path in data[package][1]:
                if path.endswith('.lean') and path.startswith(prefix):
                    module = path[len(prefix):-5].replace('/', '.')
                    if any(matches(g, module) for g in lib.get('globs', lib.get('roots', [lib['name']]))):
                        value = (package, module, 'library', name, source_dir(lib))
                        queue.append(value)
                        glob_seeds.append(value)
        else:
            targets.append([package, 'module', name])
            assert not any(e.get('root', e['name']) == name for e in config.get('lean_exe', []))
            queue.append(named(name))
    assert targets == workspace['fixed_targets']

    while queue:
        value = queue.popleft()
        assert value is not None
        if value in visited:
            continue
        key, name, kind, context, directory = value
        root, inventory, config = data[key]
        item = next(lib for lib in config['lean_lib'] if lib['name'] == context) if kind == 'library' else {}
        # This separate BFS is complete only for these selected zero-precompile
        # configurations, without module-producing extra dependencies.
        assert not any(config.get(flag, False) or item.get(flag, False)
                       for flag in ['precompileModules', 'precompileImports', 'precompileLibrary'])
        assert not item.get('needs', []) and not config.get('needs', [])
        path = (directory + '/' if directory else '') + name.replace('.', '/') + '.lean'
        assert path in inventory
        raw = read_pin(root / path, inventory[path])
        visited[value] = (path, hashlib.sha256(raw).hexdigest())
        for parts in HEADER.header(raw)['imports']:
            imported = '.'.join(parts)
            target = named(imported)
            if target:
                edges.append((value, target))
                queue.append(target)
            else:
                nonlocals.add(imported)

    expected = {(r['key'][0], r['key'][1], r['context'][0], r['context'][2]): (r['source'], r['sha256'])
                for r in workspace['module_contexts']}
    actual = {(key, name, kind, context): row
              for (key, name, kind, context, directory), row in visited.items()}
    assert len(expected) == len(workspace['module_contexts'])
    assert actual == expected
    assert len({(key, name) for key, name, kind, context, directory in visited}) == len(visited)
    assert sorted(nonlocals) == workspace['nonlocal_import_names']
    executable_values = [v for v in visited if v[2] == 'executable']
    assert all(not any(target[:2] == value[:2] for _, target in edges)
               and not any(seed[:2] == value[:2] for seed in glob_seeds)
               for value in executable_values)
    counts = Counter((v[0], v[3]) for v in visited)
    results.append({
        'phase': phase['state'], 'exact_context_source_hash_rows_equal': len(visited),
        'counts': [{'package': key[0], 'context': key[1], 'count': count}
                   for key, count in sorted(counts.items())],
        'executable_roots_without_named_reach': len(executable_values),
        'nonlocal_names_equal': len(nonlocals),
        'used_candidate_resolver': False, 'used_Catalog_or_artifact_registry': False,
    })

print(json.dumps({
    'schema': 'native_helper_context_independent_source_bfs_v1',
    'source_only': True,
    'header_parser_dependency': 'frozen artifact V2 header(), SHA256 18bfac8d55c5d6bcacc35a387d743f16f82f7c84addf5a4995002d4fee081133',
    'scope': 'Exact selected pinned source closure; not a general-purpose parser or runtime auditor',
    'workspaces': results,
    'actual_capability': None, 'actual_registry': None,
    'setup_or_trace_validation': False, 'actual_jobs_audits_locks': False,
    'runtime_acceptance': False, 'proof_acceptance': False, 'full_port_complete': False,
}, indent=2, sort_keys=True))
