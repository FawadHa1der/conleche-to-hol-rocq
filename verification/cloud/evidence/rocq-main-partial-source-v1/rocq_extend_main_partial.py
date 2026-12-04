#!/usr/bin/env python3
"""Separate Main partial extension: 12 GiB ordinary compiles, 16 GiB kernel.

Frozen 0e7 partial-origin/copy/dependency/pending-source semantics are imported
by exact hash without monkeypatching. Only the ordinary Main resource profile
and this producer's identity/result schema change. No resume or chained origin.
"""
import argparse
import hashlib
import os
from pathlib import Path
import traceback

CLOUD = Path(__file__).resolve().parent
PINNED = {
    'rocq_extend_partial_v3.py': '0e7ad07f9dd7793d0dafed45026bcf71df2aff287386f9954a8e5a60d3590417',
    'rocq_extend.py': 'd68c6f2a844f83e35fccb12ae2877a0035f6c9ec4de7c3344fe8f9a3676b5aaa',
    'rocq_partial.py': '5172bd4bfc24d8d70fcff0f4a0382ac4424b2a06a602edb71ac5de16b36ab271',
}
def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

SELF_SHA = sha(__file__)
for name, digest in PINNED.items():
    if sha(CLOUD / name) != digest:
        raise RuntimeError('pinned Main extension helper changed: ' + name)
import rocq_extend_partial_v3 as baseline
ext, partial, linux_job = baseline.ext, baseline.partial, baseline.linux_job

def code_guard():
    if sha(__file__) != SELF_SHA:
        raise RuntimeError('Main partial extension driver changed after loading')
    for name, digest in PINNED.items():
        if sha(CLOUD / name) != digest:
            raise RuntimeError('pinned Main extension helper changed: ' + name)
    baseline.code_guard()
code_guard()

PROFILE = {'compile_seconds': 300, 'compile_rss_gib': 12,
           'audit_seconds': 3600, 'audit_rss_gib': 16, 'reserve_gib': 7}
# Local data copies are exposed for source reviews/tests; no frozen globals are
# assigned or modified. The selector delegates all historical pairs to 0e7.
EXCEPTION = dict(baseline.EXCEPTION)
LINUX_PENDING_SOURCE_PINS = dict(baseline.LINUX_PENDING_SOURCE_PINS)
runner_policy = baseline.runner_policy
verify_policy = baseline.verify_policy
verify_dependency_policies = baseline.verify_dependency_policies
copy_record = baseline.copy_record

def compile_policy(name, source_sha):
    partial.anchor(source_sha)
    if name in ext.fresh.PUSH + ext.fresh.WRITER:
        return baseline.compile_policy(name, source_sha)
    return runner_policy(300, 12 * linux_job.GIB)

def resource_contract():
    contract = baseline.resource_contract()
    contract.update(schema='rocq_main_partial_extension_linux_profile_v1', fixed_arguments=dict(PROFILE),
                    baseline_compile_policy=runner_policy(300, 12 * linux_job.GIB),
                    recursive_kernel_policy=runner_policy(3600, 16 * linux_job.GIB))
    return contract

def verify_origin(certificate_path, certificate_sha, prefix):
    # Historical certificate inputs must stay exactly as frozen 0e7 verifies
    # them. The new Main producer is never retroactively a historical input.
    code_guard()
    result = baseline.verify_origin(certificate_path, certificate_sha, prefix)
    code_guard()
    return result

def verify_modules(plan, build, origin, reused, tools, controls):
    evidence = ext.Evidence()
    for name in plan['order']:
        source, obj = build / (name + '.v'), build / (name + '.vo')
        marker = evidence.json(build / 'compiled' / (name + '.json'))
        deps = ext.dependencies(name, plan['modules'], build)
        if (marker['module'] != name or marker['source_sha256'] != plan['modules'][name]['sha256'] or
                marker['object_sha256'] != sha(obj) or marker['dependencies'] != deps or sha(source) != marker['source_sha256'] or
                marker['proof_acceptance'] or marker['full_port_complete']):
            raise RuntimeError('destination source/object/prerequisite marker differs: ' + name)
        if name in reused:
            path = build / 'copies' / (name + '.json')
            if marker['kind'] != 'reused_partial_certificate' or marker['copy_receipt'] != str(path):
                raise RuntimeError('partial reuse marker differs')
            record = evidence.json(path, marker['copy_receipt_sha256'])
            if record != copy_record(name, origin, build, deps):
                raise RuntimeError('ultimate compile/partial copy/kernel lineage differs')
            if sha(Path(origin['build']) / (name + '.vo')) != marker['object_sha256']:
                raise RuntimeError('partial origin object changed')
        else:
            if marker['kind'] != 'compiled':
                raise RuntimeError('new or changed module was not compiled')
            inputs = [source] + [build / (d + '.vo') for d in plan['modules'][name]['imports']] + controls
            receipt, _ = ext.verify_receipt(marker, [str(tools['coqc']), '-q', '-R', '.', 'ConLeche', name + '.v'], build,
                               inputs, [obj], origin['tool_sha256']['coqc'], evidence)
            expected = compile_policy(name, plan['modules'][name]['sha256'])
            verify_policy(receipt, expected)
            if marker.get('resource_policy') != expected:
                raise RuntimeError('compile marker differs from expected resource policy')
    evidence.recheck()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('partial-result', 'plan', 'source-pins', 'prefix', 'build'):
        parser.add_argument('--' + name, type=Path, required=True)
    parser.add_argument('--partial-result-sha256', required=True)
    parser.add_argument('--source-root', type=Path, action='append', default=[])
    parser.add_argument('--compile-seconds', type=float, default=300)
    parser.add_argument('--compile-rss-gib', type=float, default=12)
    parser.add_argument('--audit-seconds', type=float, default=3600)
    parser.add_argument('--audit-rss-gib', type=float, default=16)
    parser.add_argument('--reserve-gib', type=float, default=7)
    args = parser.parse_args()
    code_guard()
    for key, expected in PROFILE.items():
        if getattr(args, key) != expected:
            raise RuntimeError('fixed reviewed resource profile required: ' + key)
    contract = resource_contract()
    prefix, build = args.prefix.resolve(strict=True), args.build.resolve()
    build.mkdir(parents=True, exist_ok=False)
    result = {'schema': 'rocq_main_partial_extension_result_v1', 'status': 'not_passed', 'driver_sha256': SELF_SHA,
              'partial_certificate_sha256': args.partial_result_sha256, 'commands': [],
              'resource_contract': contract,
              'proof_acceptance': False, 'full_port_complete': False,
              'scope': 'fresh Main partial-origin extension execution only; independent source/correspondence acceptance required'}
    request = {k: str(v) if isinstance(v, Path) else [str(p) for p in v] if isinstance(v, list) else v for k, v in vars(args).items()}
    request['resource_contract'] = contract
    partial.write_json(build / 'request.json', request)
    try:
        for name in ('COQPATH', 'ROCQPATH', 'OCAMLPARAM', 'OCAMLRUNPARAM'):
            if os.environ.get(name):
                raise RuntimeError('unsupported ambient runtime override: ' + name)
        runtime = ext.runtime_paths(prefix)
        if any(not Path(path).is_dir() for path in runtime.values()):
            raise RuntimeError('missing selected runtime directory')
        os.environ.update(runtime)
        os.environ['PATH'] = str(prefix / 'bin') + os.pathsep + os.environ.get('PATH', '')
        plan_path, pins_path = args.plan.resolve(strict=True), args.source_pins.resolve(strict=True)
        plan_sha, pins_sha = sha(plan_path), sha(pins_path)
        plan, pins = ext.read(plan_path), ext.read(pins_path)
        if sha(plan_path) != plan_sha or sha(pins_path) != pins_sha:
            raise RuntimeError('new plan/pins changed while reading')
        order, entries, targets = ext.validate_plan(plan)
        if pins != {n: entries[n]['sha256'] for n in entries}:
            raise RuntimeError('complete independently reviewed new-source pins required')
        roots = [ext.ROOT.resolve(), *[p.resolve(strict=True) for p in args.source_root]]
        sources = {n: (ext.ROOT / entries[n]['path']).resolve(strict=True) for n in order}
        for n, path in sources.items():
            if not any(path.is_relative_to(root) for root in roots) or sha(path) != entries[n]['sha256']:
                raise RuntimeError('source outside allowed root or changed: ' + n)
        origin = verify_origin(args.partial_result, args.partial_result_sha256, prefix)
        reused = ext.select_reuse(origin['modules'], plan)
        if not reused:
            raise RuntimeError('no certified reusable modules; use a fresh build')
        (build / 'compiled').mkdir()
        (build / 'copies').mkdir()
        ext.copy_checked(plan_path, build / 'source-plan.json', plan_sha)
        ext.copy_checked(pins_path, build / 'source-pins.json', pins_sha)
        for n in order:
            ext.copy_checked(sources[n], build / (n + '.v'), entries[n]['sha256'])
        snapshots = ext.snapshot_origin(origin, build)
        partial.write_json(build / 'origin-index.json', {
            'partial_certificate': origin['certificate'], 'partial_certificate_sha256': origin['certificate_sha256'],
            'partial_preflight_sha256': origin['preflight_sha256'], 'partial_kernel_receipt': origin['partial_kernel_receipt'],
            'original_build': origin['original_build'], 'original_identity_sha256': origin['original_identity_sha256'],
            'metadata': snapshots, 'origin_artifacts': origin['artifacts'], 'all_origin_generations_must_remain_unchanged': True})
        identity = {'schema': 'rocq_main_partial_extension_identity_v1', 'driver_sha256': SELF_SHA,
            'resource_contract': contract, 'request_sha256': sha(build / 'request.json'),
            'pinned_helpers': {**PINNED, **ext.FROZEN}, 'plan_sha256': plan_sha, 'source_pins_sha256': pins_sha,
            'partial_certificate_sha256': origin['certificate_sha256'], 'partial_preflight_sha256': origin['preflight_sha256'],
            'original_identity_sha256': origin['original_identity_sha256'], 'origin_index_sha256': sha(build / 'origin-index.json'),
            'runtime': runtime, 'library_sha256': origin['library_sha256'], 'tool_sha256': origin['tool_sha256'],
            'reused_modules': sorted(reused), 'compile_modules': [n for n in order if n not in reused],
            'proof_acceptance': False, 'full_port_complete': False}
        partial.write_json(build / 'identity.json', identity)
        controls = [build / name for name in ('identity.json', 'request.json', 'source-plan.json', 'source-pins.json', 'origin-index.json')]
        controls += [plan_path, pins_path, Path(origin['certificate']), Path(origin['build']) / 'preflight.json',
                     Path(__file__), *[CLOUD / name for name in [*PINNED, *ext.FROZEN]]]
        controls = list(dict.fromkeys(p.resolve(strict=True) for p in controls))
        hashes = {str(p): sha(p) for p in controls}
        hashes[str(plan_path)], hashes[str(pins_path)] = plan_sha, pins_sha
        tools = {n: prefix / 'bin' / n for n in ('coqc', 'coqchk', 'coqdep', 'ocamlc')}
        def guard():
            code_guard()
            for path, digest in hashes.items():
                if sha(path) != digest:
                    raise RuntimeError('partial extension control changed: ' + path)
        def execute(label, command, inputs, outputs, seconds, rss):
            guard()
            attempt, receipt = linux_job.run(command, build, build / 'evidence', inputs + controls, outputs,
                                             seconds, rss, int(args.reserve_gib * linux_job.GIB))
            ref = ext.receipt_ref(attempt / 'receipt.json')
            result['commands'].append({'label': label, **ref})
            guard()
            if receipt['status'] != 'command_passed_not_proof_accepted':
                raise RuntimeError(label + ' failed: ' + str(attempt))
            verify_policy(receipt, runner_policy(seconds, rss))
            return attempt, ref
        dep_inputs = [build / (n + '.v') for n in order]
        command = [str(tools['coqdep']), '-sort', '-R', '.', 'ConLeche'] + [n + '.v' for n in order]
        attempt, ref = execute('coqdep_sort', command, dep_inputs, [], 120, linux_job.GIB)
        sorted_order = ext.parse_sort((attempt / 'command.log').read_text(), plan)
        partial.write_json(build / 'coqdep.json', {'order': sorted_order, **ref})
        command = [str(tools['coqdep']), '-R', '.', 'ConLeche'] + [n + '.v' for n in order]
        attempt, ref = execute('coqdep_adjacency', command, dep_inputs, [], 120, linux_job.GIB)
        actual = ext.fresh.dependency_adjacency((attempt / 'command.log').read_text(), entries, build, prefix)
        partial.write_json(build / 'dependency-adjacency.json', {'imports': actual, **ref})
        for index, name in enumerate(sorted_order):
            guard()
            source, obj = build / (name + '.v'), build / (name + '.vo')
            deps = ext.dependencies(name, entries, build)
            if sha(source) != entries[name]['sha256'] or sha(sources[name]) != entries[name]['sha256']:
                raise RuntimeError('source changed before copy/compile: ' + name)
            marker = {'module': name, 'source_sha256': entries[name]['sha256'], 'dependencies': deps,
                      'proof_acceptance': False, 'full_port_complete': False}
            if name in reused:
                old = origin['modules'][name]
                for dep in entries[name]['imports']:
                    if deps[dep]['object_sha256'] != origin['modules'][dep]['object_sha256']:
                        raise RuntimeError('reusable object prerequisite changed: ' + name)
                ext.copy_checked(Path(origin['build']) / (name + '.vo'), obj, old['object_sha256'])
                path = build / 'copies' / (name + '.json')
                partial.write_json(path, copy_record(name, origin, build, deps))
                marker.update(kind='reused_partial_certificate', object_sha256=old['object_sha256'],
                              copy_receipt=str(path), copy_receipt_sha256=sha(path))
            else:
                inputs = [source] + [build / (dep + '.vo') for dep in entries[name]['imports']]
                command = [str(tools['coqc']), '-q', '-R', '.', 'ConLeche', name + '.v']
                policy = compile_policy(name, entries[name]['sha256'])
                _, ref = execute('compile_' + name, command, inputs, [obj], policy['timeout_seconds'], policy['rss_cap_bytes'])
                marker.update(kind='compiled', object_sha256=sha(obj), resource_policy=policy, **ref)
            partial.write_json(build / 'compiled' / (name + '.json'), marker)
            print(f'{index + 1}/{len(order)} {name}: {marker["kind"]}', flush=True)
        def final_guard():
            guard()
            if verify_origin(Path(origin['certificate']), origin['certificate_sha256'], prefix) != origin:
                raise RuntimeError('strict partial certificate changed during extension')
            for path, row in snapshots.items():
                if sha(path) != row['sha256'] or sha(row['snapshot']) != row['sha256']:
                    raise RuntimeError('preserved partial/original evidence changed')
            for name in order:
                if sha(sources[name]) != entries[name]['sha256'] or sha(build / (name + '.v')) != entries[name]['sha256']:
                    raise RuntimeError('new source changed during extension')
            ext.verify_dependency_receipts(plan, build, prefix, controls, origin['tool_sha256'])
            verify_dependency_policies(build)
            verify_modules(plan, build, origin, reused, tools, controls)
        final_guard()
        command = [str(tools['coqchk']), '-silent', '-o', '-R', '.', 'ConLeche'] + ['ConLeche.' + n for n in targets]
        inputs = [build / (n + suffix) for n in sorted_order for suffix in ('.v', '.vo')]
        attempt, ref = execute('recursive_kernel', command, inputs, [], args.audit_seconds, int(args.audit_rss_gib * linux_job.GIB))
        summary = ext.fresh.kernel_summary((attempt / 'command.log').read_text())
        final_guard()
        evidence = ext.Evidence()
        receipt, _ = ext.verify_receipt(ref, command, build, inputs + controls, [], origin['tool_sha256']['coqchk'], evidence)
        verify_policy(receipt, runner_policy(3600, 16 * linux_job.GIB))
        evidence.recheck()
        guard()
        result.update(status='partial_origin_extension_recursive_kernel_check_passed', targets=targets,
                      source_modules=len(order), reused_modules=len(reused), compiled_modules=len(order) - len(reused),
                      recursive_kernel_checked=True, assumption_categories=summary, kernel_receipt=ref,
                      partial_preflight_sha256=origin['preflight_sha256'], original_identity_sha256=origin['original_identity_sha256'],
                      identity_sha256=sha(build / 'identity.json'))
        print('Partial-origin extension recursive audit completed; correspondence acceptance remains pending.', flush=True)
    except BaseException:
        result['exception'] = traceback.format_exc()
        raise
    finally:
        partial.write_json(build / 'main-partial-extension-result.json', result)

if __name__ == '__main__':
    main()
