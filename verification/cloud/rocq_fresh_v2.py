#!/usr/bin/env python3
"""Fresh-only serial Linux Rocq build with the reviewed V3 resource policy.

Consumes an explicit source-hashed dependency plan; resuming is unsupported.
Never imports historical
.vo objects or updates accepted checkpoints. A completed run remains subject to
independent source/correspondence review before any accepted boundary advances.
"""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import sys
import uuid

from linux_job import GIB, exclusive_json, run, sha
# Capture the dependency helper before importing its path/target policy.
DEPENDENCY_HELPER = Path(__file__).with_name('rocq_dependencies.py').resolve()
DEPENDENCY_HELPER_SHA256 = sha(DEPENDENCY_HELPER)
from rocq_dependencies import ROOT, PUSH, WRITER
if sha(DEPENDENCY_HELPER) != DEPENDENCY_HELPER_SHA256:
    raise RuntimeError('dependency helper changed during import')

CATEGORIES = ['Axioms:', 'Constants/Inductives relying on type-in-type:',
              'Constants/Inductives relying on unsafe (co)fixpoints:',
              'Inductives whose positivity is assumed:']


# Exact-source Linux resource profile, separately reviewed after two measured
# RSS stops. These bounds grant no statement/correspondence status and do not
# establish that a future compile will fit; admission and own-job monitoring stay.
EXCEPTION = {
    'module': 'AguaLFrontStringCoreGrowth',
    'source_sha256': '474f628bb1ce52b8516d00ce180870f6f5ab426a4c2ed649797dddaf16d6e20a',
    'original_rss_cap_bytes': 384 * 1024 ** 2,
    'rss_cap_bytes': 512 * 1024 ** 2,
    'timeout_seconds': 45,
    'nonmatching_source_policy': 'retain original historical 384 MiB / 45 seconds',
}
LINUX_PENDING_SOURCE_PINS = {
    'AguaLTypedNameStringInternModel': '8f667ba0f0a87fb8a0d27e5049d997d984d054ee15bd7bb0713832d8cdee5a24',
    'AguaLTypedNameStringInternPush': '1aebe4f0c4b2b5e8a021fcaccb1d7eb1b9a5779e274e1a01484b1b7f749cc030',
    'AguaLTypedNameStringInternSlices': '398885260c41ab6a5ae6ad4df664387d9852be40a23ffd807fce6944ca47b780',
    'AguaLTypedNameStringInternPushWF': '5737de783f0ca0898c1136505acd41a8d9a6bdd3f99c213e4567c2baa19731a9',
    'AguaLFrontTypedStringQuery': '565812ad073aca173a12934f350b09740dcad5d1f30c72c2284b798ee6801362',
    'AguaLFrontTypedStringLoaded': '6f783da17319b69935c04afd3df1fda5bff5b561033ee1bf8500609b1c39a3ec',
}
PROFILE = {'compile_seconds': 300, 'compile_rss_gib': 4,
           'audit_seconds': 3600, 'audit_rss_gib': 4, 'reserve_gib': 7}

def runner_policy(seconds, rss):
    return {'timeout_seconds': seconds, 'rss_cap_bytes': rss,
            'reserve_bytes': 7 * GIB, 'sampling_seconds': 0.1,
            'admission': 'headroom >= RSS cap + reserve',
            'live': 'headroom >= reserve; summed process-group RSS <= cap',
            'warning': 'sampling is not an allocation reservation or hard cgroup limit'}

def compile_policy(name, source_sha):
    if not isinstance(source_sha, str) or not re.fullmatch(r'[0-9a-f]{64}', source_sha):
        raise RuntimeError('explicit reviewed lowercase SHA256 required')
    if name == EXCEPTION['module'] and source_sha == EXCEPTION['source_sha256']:
        return runner_policy(45, 512 * 1024 ** 2)
    if LINUX_PENDING_SOURCE_PINS.get(name) == source_sha:
        return runner_policy(45, GIB)
    if name in PUSH + WRITER:
        return runner_policy(45, 384 * 1024 ** 2)
    return runner_policy(300, 4 * GIB)

def resource_contract():
    return {'schema': 'rocq_fresh_linux_profile_v2',
            'fixed_arguments': dict(PROFILE), 'exact_source_exception': dict(EXCEPTION),
            'linux_pending_source_exceptions': [
                {'module': name, 'source_sha256': digest, 'original_rss_cap_bytes': 384 * 1024 ** 2,
                 'rss_cap_bytes': GIB, 'timeout_seconds': 45,
                 'nonmatching_source_policy': 'retain original historical 384 MiB / 45 seconds'}
                for name, digest in sorted(LINUX_PENDING_SOURCE_PINS.items())],
            'dependency_policy': runner_policy(120, GIB),
            'baseline_compile_policy': runner_policy(300, 4 * GIB),
            'historical_compile_policy': runner_policy(45, 384 * 1024 ** 2),
            'recursive_kernel_policy': runner_policy(3600, 4 * GIB)}

def verify_policy(receipt, expected):
    if receipt.get('policy') != expected:
        raise RuntimeError('command receipt differs from expected resource policy')


def verify_dependency_helper(expected, path=DEPENDENCY_HELPER):
    if sha(path) != expected:
        raise RuntimeError('dependency helper changed during replay')


def run_with_dependency_identity(expected, *args, helper_path=DEPENDENCY_HELPER, **kwargs):
    verify_dependency_helper(expected, helper_path)
    try:
        return run(*args, **kwargs)
    finally:
        verify_dependency_helper(expected, helper_path)


def libraries(prefix):
    # Include launcher binaries, OCaml interfaces, runtime configuration and all
    # installed library artifacts; do not presume a wrapper is the kernel.
    return {str(p.relative_to(prefix)): sha(p) for directory in ('bin', 'lib')
            for p in sorted((prefix / directory).rglob('*')) if p.is_file()}


def kernel_summary(text):
    if text.count('CONTEXT SUMMARY') != 1:
        raise RuntimeError('missing or repeated kernel context summary')
    summary = text.split('CONTEXT SUMMARY', 1)[1]
    for category in CATEGORIES:
        if summary.count(category) != 1 or not re.search(
                r'^\*\s*' + re.escape(category) + r'\s*<none>[ \t]*$', summary, re.M):
            raise RuntimeError('nonempty, duplicate or missing assumption category: ' + category)
    return {category: 'empty' for category in CATEGORIES}


def validate_order(order, entries, expected):
    if not order or len(order) != len(set(order)) or set(order) != set(expected):
        raise RuntimeError('coqdep dependency closure differs from source plan')
    seen = set()
    for name in order:
        if not set(entries[name]['imports']) <= seen:
            raise RuntimeError('coqdep order disagrees with source dependency plan')
        seen.add(name)


def checked_receipt(saved, command, cwd, inputs, outputs, executable_hash):
    path = Path(saved['receipt'])
    if sha(path) != saved['receipt_sha256']:
        raise RuntimeError('receipt changed')
    receipt = json.loads(path.read_text())
    if (receipt['status'] != 'command_passed_not_proof_accepted' or
        receipt['runner_sha256'] != sha(Path(__file__).with_name('linux_job.py')) or
        receipt['exit_code'] != 0 or receipt['failure'] is not None or
        receipt['executable']['path'] != str(Path(command[0]).resolve()) or
        receipt['command'] != command or receipt['cwd'] != str(cwd) or
        receipt['executable']['sha256'] != executable_hash or
        receipt['inputs'] != {str(p.resolve()): sha(p) for p in inputs} or
        receipt['expected_outputs'] != [str(p.resolve()) for p in outputs] or
        receipt.get('outputs', {}) != {str(p.resolve()): sha(p) for p in outputs}):
        raise RuntimeError('receipt command/input/output linkage mismatch')
    for name, digest in receipt['evidence_files'].items():
        if Path(name).name != name or sha(path.parent / name) != digest:
            raise RuntimeError('receipt evidence changed')
    return path.parent



def dependency_adjacency(text, entries, build, prefix):
    actual = {}
    for line in text.replace(chr(92) + chr(10), ' ').splitlines():
        if not line.strip():
            continue
        if ':' not in line:
            raise RuntimeError('unexpected dependency output: ' + line)
        lhs, rhs = line.split(':', 1)
        targets = [Path(p).stem for p in lhs.split() if p.endswith('.vo')]
        if not targets:
            continue
        if len(targets) != 1 or targets[0] not in entries or targets[0] in actual:
            raise RuntimeError('invalid/duplicate dependency target')
        imports = set()
        for token in rhs.split():
            if not token.endswith('.vo'):
                continue
            path = (build / token).resolve()
            if path.parent == build:
                if path.stem not in entries:
                    raise RuntimeError('unplanned local dependency: ' + token)
                imports.add(path.stem)
            elif not path.is_relative_to(prefix):
                raise RuntimeError('dependency outside pinned source/library paths: ' + token)
        actual[targets[0]] = imports
    if set(actual) != set(entries):
        raise RuntimeError('missing dependency adjacency entries')
    for name, deps in actual.items():
        if deps != set(entries[name]['imports']):
            raise RuntimeError('authoritative dependency adjacency differs: ' + name)
    return {name: sorted(deps) for name, deps in actual.items()}


def source_provenance(entries, extra_pins=None):
    checkpoint = ROOT / 'verification/x64/checker-typed-name-string-projection-checkpoint.json'
    if sha(checkpoint) != '29e092855e613083e25bba4efc3be18712504b3565cddda538dd30a835b925b5':
        raise RuntimeError('accepted5684 historical checkpoint hash mismatch')
    accepted = json.loads(checkpoint.read_text())
    pins = {n: v['source_sha256'] for n, v in {**accepted['dependencies'], **accepted['targets']}.items()}
    records = {str(checkpoint): sha(checkpoint)}
    pending = {}
    pending_records = {'x64-typed-name-string-push-source-checkpoint.json': '4e7a859161491a3dfbe09388a734260be217c98253466accde9b2d09a7293441',
                       'x64-typed-string-writer-source-checkpoint.json': '16e15317eb2db1d6c3ebbe4178e0d120eac218027c8b42877a5fc9382f28de9a'}
    for filename, digest in pending_records.items():
        path = ROOT / 'verification/logs' / filename
        if sha(path) != digest:
            raise RuntimeError('historical pending source record mismatch')
        records[str(path)] = digest
        pending.update({n: v['sha256'] for n, v in json.loads(path.read_text())['sources'].items()})
    # The archived second source is the prepared spacing repair, not a successful
    # compiler attempt. Only its exact bytes are used as a source pin.
    archive = ROOT / 'verification/logs/x64-typed-name-string-push-cloud-freeze-v1/attempts/AguaLTypedNameStringInternSlices-attempt02.v'
    expected_repair = '398885260c41ab6a5ae6ad4df664387d9852be40a23ffd807fce6944ca47b780'
    if sha(archive) != expected_repair:
        raise RuntimeError('archived pending syntax repair mismatch')
    pending['AguaLTypedNameStringInternSlices'] = expected_repair
    records[str(archive)] = expected_repair
    pins.update(pending)
    if extra_pins is not None:
        records[str(extra_pins)] = sha(extra_pins)
        additions = json.loads(extra_pins.read_text())
        for name, digest in additions.items():
            if name in pins and pins[name] != digest:
                raise RuntimeError('additional source pin conflicts with historical source: ' + name)
        pins.update(additions)
    for name, entry in entries.items():
        if pins.get(name) != entry['sha256']:
            raise RuntimeError('source lacks matching accepted/pending/explicit review pin: ' + name)
    return {'records': records, 'source_sha256': {n: pins[n] for n in entries},
            'scope': 'source provenance only; historical object hashes are not reused'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--plan', type=Path, required=True)
    parser.add_argument('--prefix', type=Path, required=True)
    parser.add_argument('--build', type=Path, required=True)
    parser.add_argument('--source-pins', type=Path, help='Explicit independently reviewed module-to-SHA256 additions for new work')
    parser.add_argument('--source-root', type=Path, action='append', default=[])
    parser.add_argument('--compile-seconds', type=float, default=300)
    parser.add_argument('--compile-rss-gib', type=float, default=4)
    parser.add_argument('--audit-seconds', type=float, default=3600)
    parser.add_argument('--audit-rss-gib', type=float, default=4)
    parser.add_argument('--reserve-gib', type=float, default=7)
    args = parser.parse_args()
    for key, expected in PROFILE.items():
        if getattr(args, key) != expected:
            parser.error('fixed reviewed resource profile required: ' + key)
    dependency_digest = DEPENDENCY_HELPER_SHA256
    verify_dependency_helper(dependency_digest)
    def proof_run(*args, **kwargs):
        return run_with_dependency_identity(dependency_digest, *args, **kwargs)
    plan_path, prefix, build = args.plan.resolve(), args.prefix.resolve(), args.build.resolve()
    for name in ('COQPATH', 'ROCQPATH', 'OCAMLPARAM', 'OCAMLRUNPARAM'):
        if os.environ.get(name):
            raise RuntimeError('unsupported ambient runtime override: ' + name)
    runtime = {'ROCQLIB': str(prefix / 'lib/coq'), 'COQLIB': str(prefix / 'lib/coq'),
               'ROCQRUNTIMELIB': str(prefix / 'lib/rocq-runtime'), 'OCAMLLIB': str(prefix / 'lib/ocaml'),
               'OCAMLPATH': str(prefix / 'lib'), 'CAML_LD_LIBRARY_PATH': str(prefix / 'lib/stublibs')}
    for name, path in runtime.items():
        if not Path(path).is_dir():
            raise RuntimeError('missing pinned runtime path: ' + name + '=' + path)
    os.environ.update(runtime)
    os.environ['PATH'] = str(prefix / 'bin') + os.pathsep + os.environ.get('PATH', '')
    allowed_roots = [ROOT.resolve(), *[p.resolve(strict=True) for p in args.source_root]]
    plan = json.loads(plan_path.read_text())
    order, entries, targets = plan['order'], plan['modules'], plan['targets']
    if not targets or len(set(targets)) != len(targets) or not order or len(set(order)) != len(order) or set(order) != set(entries) or not set(targets) <= set(order):
        raise RuntimeError('invalid source plan')
    provenance = source_provenance(entries, args.source_pins.resolve() if args.source_pins else None)
    tools = {name: prefix / 'bin' / name for name in ('coqc', 'coqchk', 'coqdep', 'ocamlc')}
    tool_hashes = {name: sha(path) for name, path in tools.items()}
    lib_hashes = libraries(prefix)
    if not lib_hashes:
        raise RuntimeError('empty proof library inventory')
    for name in order:
        if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', name):
            raise RuntimeError('unsupported module name')
        entry = entries[name]
        path = (ROOT / entry['path']).resolve(strict=True)
        if not any(path.is_relative_to(root) for root in allowed_roots):
            raise RuntimeError('source outside explicitly allowed source roots: ' + str(path))
        if sha(path) != entry['sha256']:
            raise RuntimeError('source plan hash mismatch: ' + name)
        if not set(entry['imports']) <= set(order[:order.index(name)]):
            raise RuntimeError('source plan is not topological: ' + name)
    identity = {'plan_sha256': sha(plan_path), 'source_provenance': provenance, 'tool_sha256': tool_hashes,
                'library_sha256': lib_hashes, 'runner_sha256': sha(Path(__file__).with_name('linux_job.py')),
                'driver_sha256': sha(__file__), 'dependency_helper_sha256': dependency_digest, 'runtime': runtime,
                'resource_contract': resource_contract(), 'fresh_only': True,
                'full_port_complete': False, 'proof_acceptance': False}
    build.mkdir(parents=True, exist_ok=False)
    (build / 'compiled').mkdir()
    exclusive_json(build / 'identity.json', identity)
    shutil.copyfile(plan_path, build / 'source-plan.json')
    for name in order:
        shutil.copyfile(ROOT / entries[name]['path'], build / (name + '.v'))
        if sha(build / (name + '.v')) != entries[name]['sha256']:
            raise RuntimeError('staged source differs from selected pin: ' + name)
    evidence = build / 'evidence'
    reserve = int(args.reserve_gib * GIB)
    for name, option, expected in [('coqc', '--version', r'version 9\.2(?:\.0)?(?:\s|$).*OCaml 5\.4\.1'),
                                   ('ocamlc', '-version', r'^5\.4\.1\s*$'),
                                   ('coqc', '-where', '^' + re.escape(runtime['ROCQLIB']) + r'\s*$')]:
        attempt, receipt = proof_run([str(tools[name]), option], build, evidence, [], [], 30, GIB, reserve)
        text = (attempt / 'command.log').read_text() if (attempt / 'command.log').exists() else ''
        if receipt['status'] != 'command_passed_not_proof_accepted' or not re.search(expected, text, re.S):
            raise RuntimeError('pinned toolchain version/library check failed: ' + str(attempt))
    # coqdep is authoritative for the local module order. Require exactly the
    # complete proposed closure; any extra/missing dependency is a hard stop.
    dep_receipt = build / 'coqdep.json'
    dep_command = [str(tools['coqdep']), '-sort', '-R', '.', 'ConLeche'] + [n + '.v' for n in order]
    dep_inputs = [build / (n + '.v') for n in order]
    if dep_receipt.exists():
        raise RuntimeError('unexpected dependency receipt in fresh build')
    attempt, receipt = proof_run(dep_command, build, evidence, dep_inputs, [],
                           120, GIB, reserve)
    verify_policy(receipt, runner_policy(120, GIB))
    if receipt['status'] != 'command_passed_not_proof_accepted':
        raise RuntimeError('coqdep failed; see ' + str(attempt))
    names = (attempt / 'command.log').read_text().split()
    if any(not re.fullmatch(r'(?:\./)?[A-Za-z][A-Za-z0-9_]*\.v', n) for n in names):
        raise RuntimeError('unexpected coqdep output; inspect ' + str(attempt))
    sorted_order = [Path(n).stem for n in names]
    validate_order(sorted_order, entries, order)
    exclusive_json(dep_receipt, {'order': sorted_order, 'receipt': str(attempt / 'receipt.json'),
                                'receipt_sha256': sha(attempt / 'receipt.json')})
    dep_command = [str(tools['coqdep']), '-R', '.', 'ConLeche'] + [n + '.v' for n in order]
    attempt, receipt = proof_run(dep_command, build, evidence, dep_inputs, [], 120, GIB, reserve)
    verify_policy(receipt, runner_policy(120, GIB))
    if receipt['status'] != 'command_passed_not_proof_accepted':
        raise RuntimeError('coqdep dependency analysis failed: ' + str(attempt))
    adjacency = dependency_adjacency((attempt / 'command.log').read_text(), entries, build, prefix)
    exclusive_json(build / ('dependency-adjacency-' + uuid.uuid4().hex + '.json'),
                   {'imports': adjacency, 'receipt': str(attempt / 'receipt.json'),
                    'receipt_sha256': sha(attempt / 'receipt.json')})
    for index, name in enumerate(sorted_order):
        source, obj = build / (name + '.v'), build / (name + '.vo')
        marker = build / 'compiled' / (name + '.json')
        inputs = [source] + [build / (dep + '.vo') for dep in entries[name]['imports']]
        command = [str(tools['coqc']), '-q', '-R', '.', 'ConLeche', name + '.v']
        if marker.exists():
            raise RuntimeError('unexpected compile marker in fresh build: ' + name)
        if obj.exists():
            raise RuntimeError('unreceipted object in build: ' + name)
        policy = compile_policy(name, entries[name]['sha256'])
        attempt, receipt = proof_run(command, build, evidence, inputs, [obj],
                                    policy['timeout_seconds'], policy['rss_cap_bytes'], policy['reserve_bytes'])
        verify_policy(receipt, policy)
        print(f'{index + 1}/{len(order)} {name}: {receipt["status"]}', flush=True)
        if receipt['status'] != 'command_passed_not_proof_accepted':
            # Preserve partial compiler outputs; a later attempt needs a fresh directory.
            partial = build / ('failed-' + name + '-' + uuid.uuid4().hex)
            partial.mkdir()
            for suffix in ('.vo', '.vos', '.vok', '.glob', '.aux'):
                artifact = build / (name + suffix)
                if artifact.exists():
                    shutil.move(artifact, partial / artifact.name)
            raise RuntimeError('compile failed; see ' + str(attempt))
        exclusive_json(marker, {'source_sha256': sha(source), 'object_sha256': sha(obj),
                                'receipt': str(attempt / 'receipt.json'),
                                'receipt_sha256': sha(attempt / 'receipt.json')})
    # Revalidate the complete compilation chain immediately before kernel entry.
    for name in sorted_order:
        source, obj = build / (name + '.v'), build / (name + '.vo')
        saved = json.loads((build / 'compiled' / (name + '.json')).read_text())
        checked_receipt(saved, [str(tools['coqc']), '-q', '-R', '.', 'ConLeche', name + '.v'], build,
                        [source] + [build / (dep + '.vo') for dep in entries[name]['imports']], [obj], tool_hashes['coqc'])
        verify_policy(json.loads(Path(saved['receipt']).read_text()), compile_policy(name, entries[name]['sha256']))
        if sha(source) != entries[name]['sha256'] or sha(obj) != saved['object_sha256']:
            raise RuntimeError('source/object changed before kernel audit: ' + name)
    if libraries(prefix) != lib_hashes:
        raise RuntimeError('toolchain/library changed before kernel audit')
    inputs = [build / (name + ext) for name in sorted_order for ext in ('.v', '.vo')]
    attempt, receipt = proof_run([str(tools['coqchk']), '-silent', '-o', '-R', '.', 'ConLeche'] +
                           ['ConLeche.' + name for name in targets], build, evidence, inputs, [],
                           args.audit_seconds, int(args.audit_rss_gib * GIB), reserve)
    verify_policy(receipt, runner_policy(PROFILE['audit_seconds'], PROFILE['audit_rss_gib'] * GIB))
    if receipt['status'] != 'command_passed_not_proof_accepted':
        raise RuntimeError('recursive kernel audit failed; see ' + str(attempt))
    summary = kernel_summary((attempt / 'command.log').read_text())
    if libraries(prefix) != lib_hashes or {name: sha(path) for name, path in tools.items()} != tool_hashes:
        raise RuntimeError('toolchain/library changed during replay')
    for name in order:
        if sha(ROOT / entries[name]['path']) != entries[name]['sha256']:
            raise RuntimeError('repository source changed during replay: ' + name)
    verify_dependency_helper(dependency_digest)
    exclusive_json(build / ('kernel-result-' + uuid.uuid4().hex + '.json'),
                   {'targets': targets, 'source_modules_built': len(order),
                    'recursive_kernel_checked': True, 'dependency_helper_sha256': dependency_digest, 'assumption_categories': summary,
                    'receipt': str(attempt / 'receipt.json'), 'receipt_sha256': sha(attempt / 'receipt.json'),
                    'full_port_complete': False, 'proof_acceptance': False,
                    'scope': 'fresh compilation and recursive kernel check; independent source/correspondence review still required'})
    print('Fresh recursive kernel check completed; source/correspondence acceptance remains pending.')


if __name__ == '__main__':
    main()
