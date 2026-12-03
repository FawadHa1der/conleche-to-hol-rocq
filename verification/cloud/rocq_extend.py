#!/usr/bin/env python3
"""Extend one kernel-passed fresh Linux Rocq closure; never proof acceptance.

Version 1 deliberately supports only the frozen b640 fresh driver as origin,
an identical complete toolchain inventory, a fresh destination, and a complete
explicit new-source pin map. No resume, historical objects or extension origins.
"""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import sys
import traceback

CLOUD = Path(__file__).resolve().parent
FROZEN = {
    'rocq_fresh.py': 'b640fdbc3a6027ef85de1561dd918f8cf225321e6c39f4fd38bc48d046ce826f',
    'rocq_dependencies.py': 'e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c',
    'linux_job.py': 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6',
}
def digest(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

SELF_SHA = digest(__file__)
def verify_code():
    if digest(__file__) != SELF_SHA:
        raise RuntimeError('extension driver changed after loading')
    for name, expected in FROZEN.items():
        if digest(CLOUD / name) != expected:
            raise RuntimeError('frozen helper changed: ' + name)

verify_code()
import linux_job
import rocq_fresh as fresh
verify_code()
ROOT = fresh.ROOT

def read(path):
    return json.loads(Path(path).read_text())

def runtime_paths(prefix):
    return {'ROCQLIB': str(prefix / 'lib/coq'), 'COQLIB': str(prefix / 'lib/coq'),
            'ROCQRUNTIMELIB': str(prefix / 'lib/rocq-runtime'), 'OCAMLLIB': str(prefix / 'lib/ocaml'),
            'OCAMLPATH': str(prefix / 'lib'), 'CAML_LD_LIBRARY_PATH': str(prefix / 'lib/stublibs')}

def validate_plan(plan):
    order, entries, targets = plan['order'], plan['modules'], plan['targets']
    if (not targets or len(targets) != len(set(targets)) or not order or
            len(order) != len(set(order)) or set(order) != set(entries) or not set(targets) <= set(entries) or
            plan.get('proof_acceptance') or plan.get('full_port_complete')):
        raise RuntimeError('invalid plan module/target set')
    seen = set()
    for name in order:
        entry = entries[name]
        if (not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', name) or
                not re.fullmatch(r'[0-9a-f]{64}', entry['sha256']) or
                not isinstance(entry['path'], str) or len(entry['imports']) != len(set(entry['imports'])) or
                not set(entry['imports']) <= seen):
            raise RuntimeError('invalid module or non-topological imports: ' + name)
        seen.add(name)
    reachable = set()
    def visit(name):
        if name not in reachable:
            reachable.add(name)
            for dep in entries[name]['imports']:
                visit(dep)
    for target in targets:
        visit(target)
    if reachable != set(entries):
        raise RuntimeError('plan contains modules outside the kernel target closure')
    return order, entries, targets

class Evidence:
    """One verification pass with explicit metadata and artifact manifests."""
    def __init__(self):
        self.metadata = {}
        self.artifacts = {}

    def check(self, path, expected, metadata=False):
        path = Path(path).resolve(strict=True)
        target = self.metadata if metadata else self.artifacts
        key = str(path)
        if key not in target:
            actual = digest(path)
            if actual != expected:
                raise RuntimeError('changed evidence/artifact: ' + key)
            target[key] = actual
        elif target[key] != expected:
            raise RuntimeError('conflicting evidence digest: ' + key)
        return path

    def json(self, path, expected=None):
        path = Path(path).resolve(strict=True)
        if expected is not None and not re.fullmatch(r'[0-9a-f]{64}', expected):
            raise RuntimeError('explicit SHA256 must be a complete lowercase digest')
        self.check(path, digest(path) if expected is None else expected, True)
        return read(path)

    def artifact_hash(self, path):
        path = Path(path).resolve(strict=True)
        key = str(path)
        if key not in self.artifacts:
            self.artifacts[key] = digest(path)
        return self.artifacts[key]

    def recheck(self):
        for path, expected in {**self.metadata, **self.artifacts}.items():
            if digest(path) != expected:
                raise RuntimeError('evidence changed during verification: ' + path)

def receipt_ref(path):
    return {'receipt': str(Path(path).resolve(strict=True)), 'receipt_sha256': digest(path)}

def verify_receipt(ref, command, cwd, inputs, outputs, executable_hash, evidence):
    path = Path(ref['receipt']).resolve(strict=True)
    if not path.is_relative_to(cwd / 'evidence') or path.name != 'receipt.json':
        raise RuntimeError('receipt outside its build evidence directory')
    r = evidence.json(path, ref['receipt_sha256'])
    expected_inputs = {str(Path(p).resolve(strict=True)): evidence.artifact_hash(p) for p in inputs}
    expected_outputs = {str(Path(p).resolve(strict=True)): evidence.artifact_hash(p) for p in outputs}
    if (r['status'] != 'command_passed_not_proof_accepted' or r['exit_code'] != 0 or r['failure'] is not None or
            r['runner_sha256'] != FROZEN['linux_job.py'] or r['command'] != command or r['cwd'] != str(cwd) or
            r['inputs'] != expected_inputs or r.get('outputs', {}) != expected_outputs or
            r['expected_outputs'] != list(expected_outputs) or r['proof_acceptance'] or r['full_port_complete'] or
            r['executable'] != {'path': str(Path(command[0]).resolve(strict=True)), 'sha256': executable_hash}):
        raise RuntimeError('receipt command/source/prerequisite/output linkage mismatch')
    required = {'request.json', 'admission.json', 'command.log', 'samples.jsonl', 'final-memory.json'}
    if not required <= set(r['evidence_files']):
        raise RuntimeError('incomplete command evidence')
    for name, value in r['evidence_files'].items():
        if Path(name).name != name:
            raise RuntimeError('invalid evidence filename')
        evidence.check(path.parent / name, value, True)
    request = read(path.parent / 'request.json')
    for key in ('command', 'cwd', 'executable', 'inputs', 'expected_outputs', 'runner_sha256', 'policy'):
        if request[key] != r[key]:
            raise RuntimeError('request and receipt differ: ' + key)
    for p, value in {**expected_inputs, **expected_outputs, r['executable']['path']: executable_hash}.items():
        evidence.check(p, value)
    return r, path.parent

def parse_sort(text, plan):
    names = text.split()
    if any(not re.fullmatch(r'(?:\./)?[A-Za-z][A-Za-z0-9_]*\.v', name) for name in names):
        raise RuntimeError('unexpected coqdep sort output')
    order = [Path(name).stem for name in names]
    fresh.validate_order(order, plan['modules'], plan['order'])
    return order

def verify_origin(result_path, expected_result_sha, prefix, expected_identity_sha):
    """Read-only complete verification of the one permitted origin format."""
    verify_code()
    for expected in (expected_result_sha, expected_identity_sha):
        if not isinstance(expected, str) or not re.fullmatch(r'[0-9a-f]{64}', expected):
            raise RuntimeError('explicit origin anchors require a complete lowercase digest')
    prefix = prefix.resolve(strict=True)
    result_path = result_path.resolve(strict=True)
    origin = result_path.parent
    if not re.fullmatch(r'kernel-result-[0-9a-f]+\.json', result_path.name):
        raise RuntimeError('explicit fresh-driver kernel result required')
    evidence = Evidence()
    result = evidence.json(result_path, expected_result_sha)
    identity = evidence.json(origin / 'identity.json', expected_identity_sha)
    plan = evidence.json(origin / 'source-plan.json', identity['plan_sha256'])
    order, entries, targets = validate_plan(plan)
    if (identity['driver_sha256'] != FROZEN['rocq_fresh.py'] or identity['runner_sha256'] != FROZEN['linux_job.py'] or
            identity.get('dependency_helper_sha256') != FROZEN['rocq_dependencies.py'] or
            identity['runtime'] != runtime_paths(prefix) or identity['proof_acceptance'] or identity['full_port_complete']):
        raise RuntimeError('unsupported origin driver/runtime identity')
    libraries = fresh.libraries(prefix)
    tools = {n: prefix / 'bin' / n for n in ('coqc', 'coqchk', 'coqdep', 'ocamlc')}
    tool_hashes = {n: digest(p) for n, p in tools.items()}
    if identity['library_sha256'] != libraries or identity['tool_sha256'] != tool_hashes:
        raise RuntimeError('origin and selected complete toolchain inventory differ')
    base_records = fresh.source_provenance({})['records']
    extra = set(identity['source_provenance']['records']) - set(base_records)
    if len(extra) > 1:
        raise RuntimeError('unsupported origin source provenance additions')
    recomputed = fresh.source_provenance(entries, Path(next(iter(extra))) if extra else None)
    if identity['source_provenance'] != recomputed:
        raise RuntimeError('origin source provenance does not reproduce')
    for p, value in recomputed['records'].items():
        evidence.check(p, value, True)
    for name in order:
        evidence.check(origin / (name + '.v'), entries[name]['sha256'])
    # Version receipts are not acceptance by themselves, but must exist and
    # agree with the exact pinned binaries/runtime used by this generation.
    version_specs = [('coqc', '--version', r'version 9\.2(?:\.0)?(?:\s|$).*OCaml 5\.4\.1'),
                     ('ocamlc', '-version', r'^5\.4\.1\s*$'),
                     ('coqc', '-where', '^' + re.escape(identity['runtime']['ROCQLIB']) + r'\s*$')]
    for tool, flag, pattern in version_specs:
        matches = []
        for receipt_path in sorted((origin / 'evidence').glob('*/receipt.json')):
            candidate = read(receipt_path)
            if candidate.get('command') == [str(tools[tool]), flag] and candidate.get('status') == 'command_passed_not_proof_accepted':
                matches.append(receipt_path)
        if not matches:
            raise RuntimeError('origin lacks successful pinned version receipt')
        _, attempt = verify_receipt(receipt_ref(matches[-1]), [str(tools[tool]), flag], origin, [], [], tool_hashes[tool], evidence)
        if not re.search(pattern, (attempt / 'command.log').read_text(), re.S):
            raise RuntimeError('origin version/library output mismatch')
    dep_inputs = [origin / (n + '.v') for n in order]
    dep = evidence.json(origin / 'coqdep.json')
    command = [str(tools['coqdep']), '-sort', '-R', '.', 'ConLeche'] + [n + '.v' for n in order]
    _, attempt = verify_receipt(dep, command, origin, dep_inputs, [], tool_hashes['coqdep'], evidence)
    sorted_order = parse_sort((attempt / 'command.log').read_text(), plan)
    if dep['order'] != sorted_order:
        raise RuntimeError('origin retained dependency sort differs')
    adjacency_files = sorted(origin.glob('dependency-adjacency-*.json'))
    if not adjacency_files:
        raise RuntimeError('origin authoritative dependency adjacency missing')
    for path in adjacency_files:
        record = evidence.json(path)
        command = [str(tools['coqdep']), '-R', '.', 'ConLeche'] + [n + '.v' for n in order]
        _, attempt = verify_receipt(record, command, origin, dep_inputs, [], tool_hashes['coqdep'], evidence)
        actual = fresh.dependency_adjacency((attempt / 'command.log').read_text(), entries, origin, prefix)
        if record['imports'] != actual:
            raise RuntimeError('origin retained adjacency differs')
    modules = {}
    for name in sorted_order:
        marker_path = origin / 'compiled' / (name + '.json')
        marker = evidence.json(marker_path)
        source, obj = origin / (name + '.v'), origin / (name + '.vo')
        inputs = [source] + [origin / (d + '.vo') for d in entries[name]['imports']]
        command = [str(tools['coqc']), '-q', '-R', '.', 'ConLeche', name + '.v']
        verify_receipt(marker, command, origin, inputs, [obj], tool_hashes['coqc'], evidence)
        if marker['source_sha256'] != entries[name]['sha256'] or marker['object_sha256'] != evidence.artifact_hash(obj):
            raise RuntimeError('origin compiled marker differs: ' + name)
        modules[name] = {'source_sha256': marker['source_sha256'], 'object_sha256': marker['object_sha256'],
                         'imports': entries[name]['imports'], 'compile_receipt': {k: marker[k] for k in ('receipt', 'receipt_sha256')},
                         'marker': str(marker_path), 'marker_sha256': digest(marker_path)}
    command = [str(tools['coqchk']), '-silent', '-o', '-R', '.', 'ConLeche'] + ['ConLeche.' + n for n in targets]
    kernel_inputs = [origin / (n + ext) for n in sorted_order for ext in ('.v', '.vo')]
    _, attempt = verify_receipt(result, command, origin, kernel_inputs, [], tool_hashes['coqchk'], evidence)
    summary = fresh.kernel_summary((attempt / 'command.log').read_text())
    if (result['targets'] != targets or result['source_modules_built'] != len(entries) or
            result['recursive_kernel_checked'] is not True or result['assumption_categories'] != summary or
            result.get('dependency_helper_sha256') != FROZEN['rocq_dependencies.py'] or
            result['proof_acceptance'] or result['full_port_complete']):
        raise RuntimeError('origin result does not bind the whole checked closure')
    evidence.recheck()
    verify_code()
    return {'build': str(origin), 'kernel_result': str(result_path), 'kernel_result_sha256': expected_result_sha,
            'identity_sha256': expected_identity_sha,
            'identity': identity, 'plan': plan, 'modules': modules,
            'metadata': evidence.metadata, 'artifacts': evidence.artifacts}

def select_reuse(origin_modules, plan):
    order, entries, _ = validate_plan(plan)
    reusable = set()
    for name in order:
        old = origin_modules.get(name)
        if (old and old['source_sha256'] == entries[name]['sha256'] and
                set(old['imports']) == set(entries[name]['imports']) and
                set(entries[name]['imports']) <= reusable):
            reusable.add(name)
    return reusable

def copy_checked(source, target, expected):
    """Exclusive durable byte copy, never a compiler or acceptance receipt."""
    source, target = Path(source), Path(target)
    if digest(source) != expected:
        raise RuntimeError('copy source changed')
    target.parent.mkdir(parents=True, exist_ok=True)
    with source.open('rb') as src, target.open('xb') as dst:
        shutil.copyfileobj(src, dst, 1024 * 1024)
        dst.flush()
        os.fsync(dst.fileno())
    if digest(source) != expected or digest(target) != expected:
        raise RuntimeError('copy source/destination identity mismatch')
    target.chmod(0o444)
    fd = os.open(target.parent, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)

def snapshot_origin(origin, build):
    snapshots = {}
    origin_path = Path(origin['build'])
    for source, expected in sorted(origin['metadata'].items()):
        p = Path(source)
        if p.is_relative_to(origin_path):
            relative = Path('origin') / p.relative_to(origin_path)
        else:
            relative = Path('external') / (hashlib.sha256(source.encode()).hexdigest() + '-' + p.name)
        destination = build / 'origin-evidence' / relative
        copy_checked(p, destination, expected)
        snapshots[source] = {'snapshot': str(destination), 'sha256': expected}
    return snapshots

def dependencies(name, entries, build):
    rows = {}
    for dep in entries[name]['imports']:
        path = build / 'compiled' / (dep + '.json')
        marker = read(path)
        if digest(build / (dep + '.v')) != marker['source_sha256'] or digest(build / (dep + '.vo')) != marker['object_sha256']:
            raise RuntimeError('destination prerequisite changed: ' + dep)
        rows[dep] = {'source_sha256': marker['source_sha256'], 'object_sha256': marker['object_sha256'],
                     'marker_sha256': digest(path)}
    return rows

def copy_record(name, origin, build, dependency_rows):
    old = origin['modules'][name]
    return {'kind': 'verified_origin_byte_copy_not_compilation', 'module': name,
            'source': str(Path(origin['build']) / (name + '.vo')), 'source_sha256': old['object_sha256'],
            'destination': str(build / (name + '.vo')), 'destination_sha256': old['object_sha256'],
            'module_source_sha256': old['source_sha256'], 'dependencies': dependency_rows,
            'origin_compile_receipt': old['compile_receipt'], 'origin_marker_sha256': old['marker_sha256'],
            'origin_kernel_result': origin['kernel_result'], 'origin_kernel_result_sha256': origin['kernel_result_sha256'],
            'origin_identity_sha256': origin['identity_sha256'],
            'proof_acceptance': False, 'full_port_complete': False}

def verify_modules(plan, build, origin, reused, tools, tool_hashes, controls):
    evidence = Evidence()
    for name in plan['order']:
        source, obj = build / (name + '.v'), build / (name + '.vo')
        marker_path = build / 'compiled' / (name + '.json')
        marker = evidence.json(marker_path)
        dep_rows = dependencies(name, plan['modules'], build)
        if (marker['module'] != name or marker['source_sha256'] != plan['modules'][name]['sha256'] or
                marker['dependencies'] != dep_rows or marker['object_sha256'] != digest(obj) or digest(source) != marker['source_sha256']):
            raise RuntimeError('destination source/object/dependency marker mismatch: ' + name)
        if name in reused:
            if marker['kind'] != 'reused':
                raise RuntimeError('reuse marker kind mismatch')
            path = build / 'copies' / (name + '.json')
            record = evidence.json(path, marker['copy_receipt_sha256'])
            if record != copy_record(name, origin, build, dep_rows) or marker['copy_receipt'] != str(path):
                raise RuntimeError('copy receipt lineage mismatch')
            if digest(Path(origin['build']) / (name + '.vo')) != marker['object_sha256']:
                raise RuntimeError('origin copied object changed')
        else:
            if marker['kind'] != 'compiled':
                raise RuntimeError('compiled marker kind mismatch')
            inputs = [source] + [build / (d + '.vo') for d in plan['modules'][name]['imports']] + controls
            verify_receipt(marker, [str(tools['coqc']), '-q', '-R', '.', 'ConLeche', name + '.v'],
                           build, inputs, [obj], tool_hashes['coqc'], evidence)
    evidence.recheck()

def verify_dependency_receipts(plan, build, prefix, controls, tool_hashes):
    evidence = Evidence()
    inputs = [build / (n + '.v') for n in plan['order']] + controls
    tool = str(prefix / 'bin/coqdep')
    retained = evidence.json(build / 'coqdep.json')
    command = [tool, '-sort', '-R', '.', 'ConLeche'] + [n + '.v' for n in plan['order']]
    _, attempt = verify_receipt(retained, command, build, inputs, [], tool_hashes['coqdep'], evidence)
    if retained['order'] != parse_sort((attempt / 'command.log').read_text(), plan):
        raise RuntimeError('new dependency sort record changed')
    retained = evidence.json(build / 'dependency-adjacency.json')
    command = [tool, '-R', '.', 'ConLeche'] + [n + '.v' for n in plan['order']]
    _, attempt = verify_receipt(retained, command, build, inputs, [], tool_hashes['coqdep'], evidence)
    actual = fresh.dependency_adjacency((attempt / 'command.log').read_text(), plan['modules'], build, prefix)
    if retained['imports'] != actual:
        raise RuntimeError('new dependency adjacency record changed')
    evidence.recheck()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('origin-kernel-result', 'plan', 'source-pins', 'prefix', 'build'):
        parser.add_argument('--' + name, type=Path, required=True)
    parser.add_argument('--origin-kernel-result-sha256', required=True)
    parser.add_argument('--origin-identity-sha256', required=True)
    parser.add_argument('--source-root', type=Path, action='append', default=[])
    parser.add_argument('--compile-seconds', type=float, default=300)
    parser.add_argument('--compile-rss-gib', type=float, default=4)
    parser.add_argument('--audit-seconds', type=float, default=3600)
    parser.add_argument('--audit-rss-gib', type=float, default=16)
    parser.add_argument('--reserve-gib', type=float, default=7)
    args = parser.parse_args()
    verify_code()
    prefix, build = args.prefix.resolve(strict=True), args.build.resolve()
    build.mkdir(parents=True, exist_ok=False)
    result = {'status': 'not_passed', 'driver_sha256': SELF_SHA, 'proof_acceptance': False,
              'origin_identity_sha256': args.origin_identity_sha256,
              'origin_kernel_result_sha256': args.origin_kernel_result_sha256,
              'full_port_complete': False, 'commands': [], 'scope': 'fresh extension execution evidence only; source/correspondence acceptance remains separate'}
    linux_job.exclusive_json(build / 'request.json', {k: str(v) if isinstance(v, Path) else [str(p) for p in v] if isinstance(v, list) else v for k, v in vars(args).items()})
    try:
        for name in ('COQPATH', 'ROCQPATH', 'OCAMLPARAM', 'OCAMLRUNPARAM'):
            if os.environ.get(name):
                raise RuntimeError('unsupported ambient runtime override: ' + name)
        runtime = runtime_paths(prefix)
        if any(not Path(p).is_dir() for p in runtime.values()):
            raise RuntimeError('missing selected runtime directory')
        os.environ.update(runtime)
        os.environ['PATH'] = str(prefix / 'bin') + os.pathsep + os.environ.get('PATH', '')
        plan_path, pins_path = args.plan.resolve(strict=True), args.source_pins.resolve(strict=True)
        plan_sha, pins_sha = digest(plan_path), digest(pins_path)
        plan, pins = read(plan_path), read(pins_path)
        if digest(plan_path) != plan_sha or digest(pins_path) != pins_sha:
            raise RuntimeError('new source plan/pins changed while reading')
        order, entries, targets = validate_plan(plan)
        if pins != {n: entries[n]['sha256'] for n in entries}:
            raise RuntimeError('complete exact independently reviewed new-source pin map required')
        roots = [ROOT.resolve(), *[p.resolve(strict=True) for p in args.source_root]]
        sources = {n: (ROOT / entries[n]['path']).resolve(strict=True) for n in order}
        for n, path in sources.items():
            if not any(path.is_relative_to(root) for root in roots) or digest(path) != entries[n]['sha256']:
                raise RuntimeError('new source outside allowed root or changed: ' + n)
        origin = verify_origin(args.origin_kernel_result, args.origin_kernel_result_sha256, prefix, args.origin_identity_sha256)
        reused = select_reuse(origin['modules'], plan)
        if not reused:
            raise RuntimeError('no reusable verified modules; use the fresh driver')
        (build / 'compiled').mkdir()
        (build / 'copies').mkdir()
        copy_checked(plan_path, build / 'source-plan.json', plan_sha)
        copy_checked(pins_path, build / 'source-pins.json', pins_sha)
        for name in order:
            copy_checked(sources[name], build / (name + '.v'), entries[name]['sha256'])
        snapshots = snapshot_origin(origin, build)
        linux_job.exclusive_json(build / 'origin-index.json', {'kernel_result': origin['kernel_result'],
            'kernel_result_sha256': origin['kernel_result_sha256'], 'origin_identity_sha256': origin['identity_sha256'], 'metadata': snapshots,
            'origin_artifacts': origin['artifacts'], 'origin_build_must_remain_unchanged': True})
        identity = {'kind': 'rocq_extension_v1', 'driver_sha256': SELF_SHA, 'frozen_helpers': FROZEN,
                    'plan_sha256': plan_sha, 'source_pins_sha256': pins_sha,
                    'origin_kernel_result_sha256': origin['kernel_result_sha256'],
                    'origin_identity_sha256': origin['identity_sha256'],
                    'origin_index_sha256': digest(build / 'origin-index.json'), 'runtime': runtime,
                    'library_sha256': origin['identity']['library_sha256'], 'tool_sha256': origin['identity']['tool_sha256'],
                    'reused_modules': sorted(reused), 'compile_modules': [n for n in order if n not in reused],
                    'proof_acceptance': False, 'full_port_complete': False}
        linux_job.exclusive_json(build / 'identity.json', identity)
        tools = {n: prefix / 'bin' / n for n in ('coqc', 'coqchk', 'coqdep', 'ocamlc')}
        controls = [build / n for n in ('identity.json', 'source-plan.json', 'source-pins.json', 'origin-index.json')]
        controls += [plan_path, pins_path, Path(origin['kernel_result']), Path(origin['build']) / 'identity.json', Path(__file__), *[CLOUD / n for n in FROZEN]]
        controls = list(dict.fromkeys(p.resolve(strict=True) for p in controls))
        control_hashes = {str(p): digest(p) for p in controls}
        control_hashes[str(plan_path)] = plan_sha
        control_hashes[str(pins_path)] = pins_sha
        def guard():
            verify_code()
            for path, expected in control_hashes.items():
                if digest(path) != expected:
                    raise RuntimeError('extension control identity changed: ' + path)
        def execute(label, command, inputs, outputs, seconds, rss):
            guard()
            attempt, receipt = linux_job.run(command, build, build / 'evidence', inputs + controls, outputs,
                                             seconds, rss, int(args.reserve_gib * linux_job.GIB))
            ref = receipt_ref(attempt / 'receipt.json')
            result['commands'].append({'label': label, **ref})
            guard()
            if receipt['status'] != 'command_passed_not_proof_accepted':
                raise RuntimeError(label + ' failed: ' + str(attempt))
            return attempt, ref
        # Fresh authoritative dependency analysis precedes all object reuse.
        dep_inputs = [build / (n + '.v') for n in order]
        cmd = [str(tools['coqdep']), '-sort', '-R', '.', 'ConLeche'] + [n + '.v' for n in order]
        attempt, ref = execute('coqdep_sort', cmd, dep_inputs, [], 120, linux_job.GIB)
        sorted_order = parse_sort((attempt / 'command.log').read_text(), plan)
        linux_job.exclusive_json(build / 'coqdep.json', {'order': sorted_order, **ref})
        cmd = [str(tools['coqdep']), '-R', '.', 'ConLeche'] + [n + '.v' for n in order]
        attempt, ref = execute('coqdep_adjacency', cmd, dep_inputs, [], 120, linux_job.GIB)
        adjacency = fresh.dependency_adjacency((attempt / 'command.log').read_text(), entries, build, prefix)
        linux_job.exclusive_json(build / 'dependency-adjacency.json', {'imports': adjacency, **ref})
        for index, name in enumerate(sorted_order):
            guard()
            source, obj = build / (name + '.v'), build / (name + '.vo')
            dep_rows = dependencies(name, entries, build)
            marker = {'module': name, 'source_sha256': entries[name]['sha256'], 'dependencies': dep_rows}
            if digest(source) != entries[name]['sha256'] or digest(sources[name]) != entries[name]['sha256']:
                raise RuntimeError('source changed before reuse/compilation: ' + name)
            if name in reused:
                old = origin['modules'][name]
                for dep in entries[name]['imports']:
                    if dep_rows[dep]['object_sha256'] != origin['modules'][dep]['object_sha256']:
                        raise RuntimeError('reused object has changed prerequisite: ' + name)
                copy_checked(Path(origin['build']) / (name + '.vo'), obj, old['object_sha256'])
                record_path = build / 'copies' / (name + '.json')
                linux_job.exclusive_json(record_path, copy_record(name, origin, build, dep_rows))
                marker.update(kind='reused', object_sha256=old['object_sha256'], copy_receipt=str(record_path), copy_receipt_sha256=digest(record_path))
            else:
                inputs = [source] + [build / (d + '.vo') for d in entries[name]['imports']]
                command = [str(tools['coqc']), '-q', '-R', '.', 'ConLeche', name + '.v']
                historical_limit = name in fresh.PUSH + fresh.WRITER
                _, ref = execute('compile_' + name, command, inputs, [obj], 45 if historical_limit else args.compile_seconds,
                                 384 * 1024 ** 2 if historical_limit else int(args.compile_rss_gib * linux_job.GIB))
                marker.update(kind='compiled', object_sha256=digest(obj), **ref)
            linux_job.exclusive_json(build / 'compiled' / (name + '.json'), marker)
            print(f'{index + 1}/{len(order)} {name}: {marker["kind"]}', flush=True)
        def final_guard():
            guard()
            current_origin = verify_origin(Path(origin['kernel_result']), origin['kernel_result_sha256'], prefix, origin['identity_sha256'])
            if current_origin != origin:
                raise RuntimeError('origin changed during extension')
            for source, row in snapshots.items():
                if digest(source) != row['sha256'] or digest(row['snapshot']) != row['sha256']:
                    raise RuntimeError('preserved origin evidence changed')
            for name in order:
                if digest(sources[name]) != entries[name]['sha256'] or digest(build / (name + '.v')) != entries[name]['sha256']:
                    raise RuntimeError('new source changed during extension: ' + name)
            verify_dependency_receipts(plan, build, prefix, controls, identity['tool_sha256'])
            verify_modules(plan, build, origin, reused, tools, identity['tool_sha256'], controls)
        final_guard()
        command = [str(tools['coqchk']), '-silent', '-o', '-R', '.', 'ConLeche'] + ['ConLeche.' + n for n in targets]
        inputs = [build / (n + ext) for n in sorted_order for ext in ('.v', '.vo')]
        attempt, ref = execute('recursive_kernel', command, inputs, [], args.audit_seconds, int(args.audit_rss_gib * linux_job.GIB))
        summary = fresh.kernel_summary((attempt / 'command.log').read_text())
        final_guard()
        kernel_evidence = Evidence()
        verify_receipt(ref, command, build, inputs + controls, [], identity['tool_sha256']['coqchk'], kernel_evidence)
        kernel_evidence.recheck()
        guard()
        result.update(status='extension_recursive_kernel_check_passed', targets=targets, source_modules=len(order),
                      compiled_modules=len(order) - len(reused), reused_modules=len(reused),
                      recursive_kernel_checked=True, assumption_categories=summary, kernel_receipt=ref,
                      identity_sha256=digest(build / 'identity.json'))
        print('Extension recursive kernel check completed; correspondence acceptance remains pending.', flush=True)
    except BaseException:
        result['exception'] = traceback.format_exc()
        raise
    finally:
        linux_job.exclusive_json(build / 'extension-result.json', result)

if __name__ == '__main__':
    main()
