"""Inventory-pinned, source-only investigation; no native/proof operations.

The pure frozen Catalog supplies ordinary Lean header/library semantics. A
separate graph traversal reports direct-import closures. Kraken/tool sources
are not read here: their helper membership is historical projection evidence.
"""
import contextlib
import datetime
import fcntl
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import re
import socket
import subprocess
import sys
import types
from unittest.mock import patch

ROOT = Path('/workspace/conleche-to-hol-rocq')
BASE = ROOT / 'verification/cloud'
OUT = BASE / 'evidence/native-challenge-scope-source-v1'
PINS = {
    'native_helper_artifact_contract_v2.py': '18bfac8d55c5d6bcacc35a387d743f16f82f7c84addf5a4995002d4fee081133',
    'native-helper-build-worker-design-v1.json': '561c369d9c4e6aa46448d769c934566678dafb3ed031178febd74bb8aa342d43',
    'native-helper-build-worker-root-design-review-v1.json': '290b63c8555b2bae7c10facf6a1565678d1405b8417df677af5a1eaabc28a6c5',
    'evidence/native-staging-v1/con-leche-source-inventory.json': 'f088528b30af5e866ad998f6f78a4257b84cae267aa738c2b17aa9bf3a647c36',
    'evidence/native-staging-v1/con-agua-source-inventory.json': 'fdcb61b9a5433c409e8b70871ca791206855c9e514c558bd93ec33aae3e38e1b',
    'evidence/native-helper-setup-source-projection-v1/projection-attempt-v1.json.gz': 'dab2919ec09c57f05855aafb5f70d0ecea96e2622ec25c6d63f8debccf7e4a75',
}
READS = {}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read(path, expected):
    raw = Path(path).read_bytes()
    if digest(raw) != expected:
        raise ValueError('changed source/control: ' + str(path))
    READS[str(path)] = {'sha256': expected, 'bytes': len(raw)}
    return raw


def save(name, value):
    with (OUT / name).open('x') as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write('\n')


def rawsave(name, data):
    p = OUT / name
    p.parent.mkdir(parents=True, exist_ok=True)
    with p.open('xb') as stream:
        stream.write(data)


def closure(modules, starts):
    seen, pending, external = set(), list(starts), set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        if name not in modules:
            external.add(name)
            continue
        seen.add(name)
        pending.extend(modules[name]['imports'])
    return {'modules': sorted(seen), 'unresolved_in_local_graph': sorted(external),
            'contains_challenge': 'ConLeche.Challenge' in seen}


def signature(text, name):
    # These four exact source declarations use a plain theorem header and :=.
    # Preserve exact header bytes separately; no elaborated type claim follows.
    marker = 'theorem ' + name + ' '
    if text.count(marker) != 1:
        raise ValueError('expected one declaration ' + name)
    start = text.index(marker)
    end = text.index(':=', start)
    return text[start:end]


def run():
    controls = {p: read(BASE / p, h) for p, h in PINS.items()}
    packed = controls['evidence/native-helper-setup-source-projection-v1/projection-attempt-v1.json.gz']
    unpacked = gzip.decompress(packed)
    if digest(unpacked) != '2cc11faef5a37caba9b0bbc4c32c8d41be451c451f0dd9cc3348334a76131559':
        raise ValueError('projection uncompressed digest')
    projection = json.loads(unpacked)
    design = json.loads(controls['native-helper-build-worker-design-v1.json'])
    packages, snapshots = {}, {}
    for key, dirname in [('conleche', 'con-leche'), ('conagua', 'con-agua')]:
        inv = json.loads(controls['evidence/native-staging-v1/' + dirname + '-source-inventory.json'])
        srcroot = Path('/workspace/upstream-' + dirname)
        sources = {p: read(srcroot / p, inv[p]) for p in sorted(inv) if p.endswith('.lean')}
        config = read(srcroot / 'lakefile.toml', inv['lakefile.toml'])
        packages[key] = {'root': 'SOURCE/' + dirname, 'config': config, 'inventory': inv, 'sources': sources}
        prefix = 'vendor/con-leche/' if key == 'conagua' else ''
        wanted = [prefix + 'ConLeche/Challenge.lean', prefix + 'ConLeche/MainTheorem.lean', 'lakefile.toml']
        if key == 'conleche':
            wanted += ['comparator.json', 'tests/ConLecheTests/Axioms.lean', 'tests/challenge.sh']
        for path in wanted:
            snapshots[key + '/' + path] = read(srcroot / path, inv[path])

    # No code from an upstream Lean source is run. All native/tool/process and
    # filesystem access is disabled during the retained-source calculation.
    catalog_mod = types.ModuleType('native_challenge_scope_catalog')
    catalog_mod.__file__ = str(BASE / 'native_helper_artifact_contract_v2.py')
    sys.modules[catalog_mod.__name__] = catalog_mod
    exec(compile(controls['native_helper_artifact_contract_v2.py'], catalog_mod.__file__, 'exec'), catalog_mod.__dict__)
    forbidden = []
    def deny(label):
        def reject(*args, **kwargs):
            forbidden.append(label)
            raise RuntimeError('forbidden source calculation operation: ' + label)
        return reject
    guard_names = ['builtins.open', 'io.open', 'os.open', 'os.stat', 'os.lstat', 'os.scandir',
        'os.listdir', 'os.walk', 'os.readlink', 'os.access', 'os.mkdir', 'os.makedirs', 'os.unlink',
        'subprocess.Popen', 'subprocess.run', 'subprocess.call', 'subprocess.check_call',
        'subprocess.check_output', 'os.system', 'os.fork', 'os.posix_spawn', 'os.kill', 'os.killpg',
        'fcntl.flock', 'fcntl.lockf', 'socket.socket', 'socket.create_connection']
    rows, comparisons = {}, []
    with contextlib.ExitStack() as guards:
        for name in guard_names:
            guards.enter_context(patch(name, side_effect=deny(name)))
        for key, version in [('conleche', '4.35.0'), ('conagua', '4.37.0-nightly-2026-10-20')]:
            model = catalog_mod.Catalog(version, {key: packages[key]}, [])
            # Parse every retained header, including sources not owned by any
            # selected library. This is a literal-header census, not a body
            # macro/dynamic-import or installed-artifact audit.
            all_headers = {p: catalog_mod.header(raw) for p, raw in packages[key]['sources'].items()}
            incoming = [{'source': p, 'sha256': packages[key]['inventory'][p]}
                        for p, h in all_headers.items() if ('ConLeche', 'Challenge') in h['imports']]
            mods = {'.'.join(k[1]): {'source': v.source, 'sha256': v.digest,
                    'library': '.'.join(v.library), 'imports': ['.'.join(n) for n in v.imports]}
                    for k, v in model.modules.items()}
            targets = [t for t in design['root_targets_from_frozen_transition_plan']
                       if t['project'] == ('con-leche' if key == 'conleche' else 'con-agua')]
            per_target = []
            for target in targets:
                if target['kind'] == 'library':
                    roots = ['.'.join(k[1]) for k in model.library_roots((key, catalog_mod.dotted(target['target'])))]
                elif target['kind'] == 'executable':
                    exe = model.executables[key, target['target']]
                    roots = [exe.get('root', target['target'])]
                    # Some executable roots are source files outside libraries.
                    for rootname in roots:
                        if rootname not in mods:
                            path = rootname.replace('.', '/') + '.lean'
                            h = all_headers[path]
                            mods[rootname] = {'source': path, 'sha256': packages[key]['inventory'][path],
                                'library': None, 'imports': ['.'.join(n) for n in h['imports']]}
                else:
                    roots = [target['target']]
                c = closure(mods, roots)
                per_target.append({'target': target['target'], 'kind': target['kind'], 'roots': roots, **c})
            main = closure(mods, ['ConLeche.MainTheorem'])
            helper_union = sorted(set(n for t in per_target for n in t['modules']))
            projected = next(w for w in projection['workspaces'] if w['version'] == version)
            projected_local = {r['key'][1] for r in projected['projected_setups'] if r['key'][0] == key}
            projection_names = [r['key'] for r in projected['projected_setups']]
            configs = model.packages[key]['config']
            default_roots = []
            for target in configs['defaultTargets']:
                libkey = (key, catalog_mod.dotted(target)) if catalog_mod.IDENT.fullmatch(target) else None
                if libkey in model.libraries:
                    roots = sorted('.'.join(x[1]) for x in model.library_roots(libkey))
                    default_roots.append({'target': target, 'kind': 'library', 'roots': roots,
                                          'challenge_is_direct_glob_seed': 'ConLeche.Challenge' in roots})
                else:
                    exe = model.executables[key, target]
                    default_roots.append({'target': target, 'kind': 'executable',
                                          'roots': [exe.get('root', target)], 'challenge_is_direct_glob_seed': False})
            rows[key] = {'version': version, 'retained_lean_sources': len(packages[key]['sources']),
                'catalog_owned_modules': len(mods), 'all_literal_header_incoming_challenge_edges': incoming,
                'all_header_count': len(all_headers), 'module_graph': mods, 'default_targets': configs['defaultTargets'],
                'default_roots': default_roots, 'helper_targets': per_target, 'helper_local_union': helper_union,
                'main_theorem_local_closure': main, 'projected_helper_module_count': projected['context_count'],
                'projected_helper_rows': [{'key': r['key'], 'source': r['source'], 'sha256': r['sha256']}
                    for r in projected['projected_setups']],
                'projected_helper_contains_challenge': any(x[1] == 'ConLeche.Challenge' for x in projection_names),
                'projected_helper_contains_main_theorem': any(x[1] == 'ConLeche.MainTheorem' for x in projection_names),
                'local_direct_closure_missing_from_frozen_projection': sorted(set(helper_union) - projected_local),
                'frozen_projected_local_modules_beyond_direct_closure': sorted(projected_local - set(helper_union)),
                'kraken_and_tool_sources_currently_read': False,
                'installed_or_dynamically_loaded_module_closure_claimed': False}
            prefix = 'vendor/con-leche/' if key == 'conagua' else ''
            challenge = packages[key]['sources'][prefix + 'ConLeche/Challenge.lean'].decode()
            solution = packages[key]['sources'][prefix + 'ConLeche/MainTheorem.lean'].decode()
            for name in ('model_exists', 'no_False_declaration'):
                a, b = signature(challenge, name), signature(solution, name)
                comparisons.append({'project': key, 'name': 'ConLeche.' + name,
                    'challenge_header': a, 'solution_header': b, 'literal_header_equal': a == b,
                    'challenge_header_sha256': digest(a.encode()), 'solution_header_sha256': digest(b.encode()),
                    'elaborated_type_identity_checked': False})
        if forbidden:
            raise RuntimeError('guard violation')
        if any(row['all_literal_header_incoming_challenge_edges'] for row in rows.values()):
            raise RuntimeError('unexpected direct Challenge import')
        if not all(row['literal_header_equal'] for row in comparisons):
            raise RuntimeError('signature source mismatch')

    # Before/after byte equality is a finite observation, not an atomic snapshot.
    for path, row in READS.items():
        if digest(Path(path).read_bytes()) != row['sha256']:
            raise RuntimeError('source/control changed after calculation: ' + path)
    for name, data in snapshots.items():
        rawsave('sources/' + name, data)
    result = {'schema': 'native_challenge_dependency_scope_source_investigation_v1',
        'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'scope': 'Retained-source library/header/direct-import analysis and comparison to frozen hypothetical helper projection.',
        'checked_inputs': READS, 'checked_input_count': len(READS), 'inputs_unchanged_after_calculation': True,
        'used_frozen_pure_catalog_sha256': PINS['native_helper_artifact_contract_v2.py'],
        'independent_graph_traversal': True, 'independent_Lean_parser_implementation': False,
        'forbidden_calls': forbidden, 'workspaces': rows, 'source_signature_comparisons': comparisons,
        'current_D_prerequisite_satisfied': False, 'current_D_contract_modified': False,
        'original_default_failure_reclassified': False, 'source_pins_modified': False,
        'actual_build_or_native_tool_executed': False, 'actual_kernel_or_axiom_audit': False,
        'proof_lock_acquired': False, 'actual_runtime_acceptance': False,
        'implementation_authorized': False, 'proof_acceptance': False, 'full_port_complete': False}
    save('analysis.json', result)
    print(json.dumps({'checked_inputs': len(READS), 'workspaces': {k: {
        'all_headers': r['all_header_count'], 'incoming_challenge': len(r['all_literal_header_incoming_challenge_edges']),
        'helper_local_union': len(r['helper_local_union']), 'main_closure': len(r['main_theorem_local_closure']['modules']),
        'main_unresolved': r['main_theorem_local_closure']['unresolved_in_local_graph'],
        'projection_extra_local': len(r['frozen_projected_local_modules_beyond_direct_closure']),
        'local_missing': r['local_direct_closure_missing_from_frozen_projection']}
        for k, r in rows.items()}, 'signature_equal': all(x['literal_header_equal'] for x in comparisons)}, sort_keys=True))


if __name__ == '__main__':
    run()
