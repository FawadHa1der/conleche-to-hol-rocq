#!/usr/bin/env python3
"""Extend exactly one independently certified Main generation.

Separate producer; no resume, relocation, second-generation origin or proof
acceptance. Every new closure receives actual coqdep and full recursive coqchk.
"""
import sys
sys.dont_write_bytecode = True
import argparse
import hashlib
import json
import os
from pathlib import Path
import traceback

CLOUD = Path(__file__).resolve().parent
PINNED = {
    'rocq_main_origin_certificate_v5.py': 'f8ecf4fd3143d4e01d5b7872d38a07e70929aadcff08cc906e8fe2f778ae7304',
    'review_rocq_main_extension.py': '573652ed38905ccb81738244aac410e0e2ecffe7197f6281414ffb1d31becd44',
    'rocq_extend_main_partial.py': '1b44c32cb467adc288cc06d108c9eb6cc33251a1c5f862f091884d71f2a88ad2',
    'review_rocq_extension_v3.py': '35c6196546c0394ee37eb7136a9f73b9d28b31b411d77eb90c2d5aa242778281',
    'rocq_extend_partial_v3.py': '0e7ad07f9dd7793d0dafed45026bcf71df2aff287386f9954a8e5a60d3590417',
    'rocq_extend.py': 'd68c6f2a844f83e35fccb12ae2877a0035f6c9ec4de7c3344fe8f9a3676b5aaa',
    'rocq_partial.py': '5172bd4bfc24d8d70fcff0f4a0382ac4424b2a06a602edb71ac5de16b36ab271',
    'rocq_fresh.py': 'b640fdbc3a6027ef85de1561dd918f8cf225321e6c39f4fd38bc48d046ce826f',
    'rocq_dependencies.py': 'e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c',
    'linux_job.py': 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6',
}

def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

SELF_SHA = sha(__file__)
for name, digest in PINNED.items():
    if sha(CLOUD / name) != digest:
        raise RuntimeError('frozen certified consumer helper changed: ' + name)
import rocq_main_origin_certificate_v5 as issuer

review = issuer.main_audit
ext, profile = review.full, review.partial
linux_job = profile.linux_job
FLAGS = {'proof_acceptance': False, 'full_port_complete': False}
PROFILE = dict(profile.PROFILE)
CONSUMER = {'path': str(Path(__file__).resolve()), 'sha256': SELF_SHA}
RESULT_NAME = 'certified-main-extension-v3-result.json'

def code_guard():
    if sha(__file__) != SELF_SHA:
        raise RuntimeError('certified Main consumer changed')
    for name, digest in PINNED.items():
        if sha(CLOUD / name) != digest:
            raise RuntimeError('frozen certified consumer helper changed: ' + name)
    issuer.code_guard()

def resource_contract():
    return {'schema': 'rocq_certified_main_extension_linux_profile_v3',
            'fixed_main_profile': profile.resource_contract()}

def verify_origin(certificate, certificate_sha, prefix):
    code_guard()
    verified = issuer.verify_certificate(certificate, certificate_sha)
    issuer.exact(verified['usable_only_by'], CONSUMER, 'concrete reviewed consumer')
    if verified['schema'] != 'verified_main_origin_certificate_v5' or verified['issuer_sha256'] != PINNED['rocq_main_origin_certificate_v5.py']:
        raise RuntimeError('only the frozen one-generation certificate is supported')
    if verified['payload']['prefix'] != str(prefix) or verified['payload']['runtime'] != ext.runtime_paths(prefix):
        raise RuntimeError('selected origin/runtime prefix differs')
    code_guard()
    issuer.supported_prefix_topology(prefix, verified['payload']['library_sha256'])
    return verified

def origin_watch(origin):
    watch = review.Audit()
    for path, binding in origin['path_bindings'].items():
        watch.bind(path)
        issuer.exact(watch.binding(Path(path)), binding, 'verified origin lexical identity')
    watch.absorb({'metadata': origin['metadata_sha256'], 'artifacts': origin['artifact_sha256']})
    roots = {Path(origin['certificate']).parent, Path(origin['payload']['build']), Path(origin['payload']['prefix'])}
    roots.update(Path(path).parent for path in origin['metadata_sha256']
                 if Path(path).name in ('identity.json', 'preflight.json'))
    for path in sorted(roots):
        watch.topology(path)
    watch.recheck()
    return watch

def copy_record(name, origin, build, dependencies):
    certified = origin['payload']['modules'][name]
    return {'kind': 'certified_main_byte_copy_not_compilation', 'module': name,
        'origin_certificate': {'path': origin['certificate'], 'sha256': origin['certificate_sha256']},
        'issuer_sha256': origin['issuer_sha256'], 'origin_main_build': origin['payload']['build'],
        'origin_main_kernel_receipt': origin['payload']['kernel_receipt'],
        'certified_module_with_complete_lineage': certified,
        'source': certified['object'], 'source_sha256': certified['object_sha256'],
        'destination_source': str(build / (name + '.v')), 'module_source_sha256': certified['source_sha256'],
        'destination_object': str(build / (name + '.vo')), 'object_sha256': certified['object_sha256'],
        'destination_prerequisites': dependencies, **FLAGS}

def snapshot_map(origin, build):
    return review.snapshot_index({'build': origin['payload']['build'],
                                 'metadata': origin['metadata_sha256']}, build)

def check_snapshot_tree(build, snapshots):
    root = build / 'origin-evidence'
    expected = set()
    for row in snapshots.values():
        path = Path(row['snapshot'])
        if not path.is_relative_to(root):
            raise RuntimeError('snapshot escaped the owned evidence tree')
        expected.add(path)
        expected.update(parent for parent in path.parents if parent != root and parent.is_relative_to(root))
    actual = set(root.rglob('*'))
    if actual != expected or any(path.is_symlink() for path in actual):
        raise RuntimeError('exact origin snapshot directory/file inventory differs')

def check_destination(build, origin, inputs):
    build = issuer.check_destination(build, origin['payload'])
    certificate_dir = Path(origin['certificate']).parent
    if build.is_relative_to(certificate_dir) or certificate_dir.is_relative_to(build):
        raise RuntimeError('destination overlaps the origin certificate')
    for path in inputs:
        resolved = Path(path).resolve(strict=True)
        if resolved.is_relative_to(build) or build.is_relative_to(resolved):
            raise RuntimeError('destination overlaps a required input')
    return build

def validate_new_plan(plan):
    issuer.keys(plan, {'schema', 'scope', 'module_count', 'order', 'modules', 'targets', *FLAGS}, 'new source plan')
    review.false_flags(plan)
    if (type(plan['schema']) is not int or plan['schema'] != 1 or
            type(plan['module_count']) is not int or type(plan['scope']) is not str or not plan['scope'] or
            type(plan['order']) is not list or type(plan['targets']) is not list or type(plan['modules']) is not dict):
        raise RuntimeError('unsupported new source plan schema')
    for name, row in plan['modules'].items():
        issuer.keys(row, {'path', 'sha256', 'imports'}, 'new source module')
        if type(name) is not str or type(row['imports']) is not list or type(row['path']) is not str or not row['path']:
            raise RuntimeError('malformed new source module')
        review.anchor(row['sha256'])
    result = ext.validate_plan(plan)
    if plan['module_count'] != len(result[0]):
        raise RuntimeError('source plan module count differs')
    return result

def verify_modules(plan, build, origin, reused, tools, controls, audit):
    entries = plan['modules']
    for name in plan['order']:
        source, obj = build / (name + '.v'), build / (name + '.vo')
        issuer.exclusive_file_identity(source)
        issuer.exclusive_file_identity(obj)
        marker_path = build / 'compiled' / (name + '.json')
        issuer.exclusive_file_identity(marker_path)
        marker = audit.json(marker_path)
        deps = ext.dependencies(name, entries, build)
        audit.remember(source, entries[name]['sha256'])
        object_sha = audit.remember(obj)
        expected = {'module': name, 'source_sha256': entries[name]['sha256'],
                    'object_sha256': object_sha, 'dependencies': deps, **FLAGS}
        if name in reused:
            old = origin['payload']['modules'][name]
            for dep in entries[name]['imports']:
                if deps[dep]['object_sha256'] != origin['payload']['modules'][dep]['object_sha256']:
                    raise RuntimeError('reused prerequisite object differs from certified generation')
            path = build / 'copies' / (name + '.json')
            issuer.exclusive_file_identity(path)
            copied = audit.json(path, marker['copy_receipt_sha256'])
            issuer.exact(copied, copy_record(name, origin, build, deps), 'complete certified copy lineage')
            if object_sha != old['object_sha256']:
                raise RuntimeError('copied object differs from certificate')
            audit.remember(old['object'], object_sha)
            expected.update(kind='reused_main_certificate', copy_receipt=str(path), copy_receipt_sha256=sha(path))
        else:
            policy = profile.compile_policy(name, entries[name]['sha256'])
            ref = {key: marker[key] for key in ('receipt', 'receipt_sha256')}
            inputs = [source] + [build / (dep + '.vo') for dep in entries[name]['imports']] + controls
            review.check_receipt(audit, ref, [str(tools['coqc']), '-q', '-R', '.', 'ConLeche', name + '.v'],
                                 build, inputs, [obj], origin['payload']['tool_sha256']['coqc'], policy)
            expected.update(kind='compiled', resource_policy=policy, **ref)
        issuer.exact(marker, expected, 'exact destination compiler/copy marker')
    audit.files(build, '*.v', [build / (name + '.v') for name in plan['order']])
    audit.files(build, '*.vo', [build / (name + '.vo') for name in plan['order']])
    audit.files(build / 'compiled', '*.json', [build / 'compiled' / (name + '.json') for name in plan['order']])
    audit.files(build / 'copies', '*.json', [build / 'copies' / (name + '.json') for name in reused])

def run(args):
    code_guard()
    for value in (args.certificate_sha256, args.plan_sha256, args.source_pins_sha256):
        review.anchor(value)
    for name in ('COQPATH', 'ROCQPATH', 'OCAMLPARAM', 'OCAMLRUNPARAM'):
        if os.environ.get(name):
            raise RuntimeError('unsupported ambient runtime override: ' + name)
    inputs_watch = review.Audit()
    prefix = inputs_watch.bind(args.prefix)
    if not prefix.is_dir():
        raise RuntimeError('selected runtime prefix is not a directory')
    plan_path, pins_path = inputs_watch.bind(args.plan), inputs_watch.bind(args.source_pins)
    plan = inputs_watch.json(args.plan, args.plan_sha256)
    pins = inputs_watch.json(args.source_pins, args.source_pins_sha256)
    order, entries, targets = validate_new_plan(plan)
    issuer.exact(pins, {name: entries[name]['sha256'] for name in order}, 'complete explicit source pins')
    roots = [inputs_watch.bind(ext.ROOT), *[inputs_watch.bind(path) for path in args.source_root]]
    if any(not path.is_dir() for path in roots):
        raise RuntimeError('source root must be an existing directory')
    sources = {}
    for name in order:
        lexical = ext.ROOT / entries[name]['path']
        source = inputs_watch.bind(lexical)
        if not any(source.is_relative_to(root) for root in roots):
            raise RuntimeError('new source outside reviewed roots: ' + name)
        inputs_watch.remember(lexical, entries[name]['sha256'])
        sources[name] = source
    origin = verify_origin(args.certificate, args.certificate_sha256, prefix)
    original_watch = origin_watch(origin)
    reused = ext.select_reuse(origin['payload']['modules'], plan)
    if not reused:
        raise RuntimeError('no certified unchanged closure is reusable; use a fresh build')
    inputs_watch.recheck()
    build = check_destination(args.build, origin, [plan_path, pins_path, *sources.values()])
    issuer.supported_prefix_topology(prefix, origin['payload']['library_sha256'])
    build.mkdir(parents=True, exist_ok=False)
    result = {'schema': 'rocq_certified_main_extension_result_v3', 'status': 'not_passed',
        'driver_sha256': SELF_SHA, 'issuer_sha256': PINNED['rocq_main_origin_certificate_v5.py'],
        'origin_certificate_sha256': args.certificate_sha256, 'commands': [],
        'resource_contract': resource_contract(), 'usable_as_origin': False, **FLAGS}
    try:
        runtime = ext.runtime_paths(prefix)
        if any(not Path(path).is_dir() for path in runtime.values()):
            raise RuntimeError('missing selected runtime directory')
        os.environ.update(runtime)
        os.environ['PATH'] = str(prefix / 'bin') + os.pathsep + os.environ.get('PATH', '')
        for name in ('compiled', 'copies'):
            (build / name).mkdir()
        directory_watch = review.Audit()
        for path in (build, build / 'compiled', build / 'copies'):
            directory_watch.bind(path)
        request = {'certificate': str(Path(args.certificate).absolute()), 'certificate_sha256': args.certificate_sha256,
            'plan': str(Path(args.plan).absolute()), 'plan_sha256': args.plan_sha256,
            'source_pins': str(Path(args.source_pins).absolute()), 'source_pins_sha256': args.source_pins_sha256,
            'prefix': str(Path(args.prefix).absolute()), 'build': str(build),
            'source_root': [str(Path(path).absolute()) for path in args.source_root],
            'resource_contract': resource_contract()}
        issuer.durable_json(build / 'request.json', request)
        ext.copy_checked(plan_path, build / 'source-plan.json', args.plan_sha256)
        ext.copy_checked(pins_path, build / 'source-pins.json', args.source_pins_sha256)
        owned = {}
        for name in order:
            path = build / (name + '.v')
            ext.copy_checked(sources[name], path, entries[name]['sha256'])
            owned[str(path)] = issuer.exclusive_file_identity(path)
        snapshots = ext.snapshot_origin({'build': origin['payload']['build'], 'metadata': origin['metadata_sha256']}, build)
        issuer.exact(snapshots, snapshot_map(origin, build), 'deterministic complete origin snapshots')
        for row in snapshots.values():
            owned[row['snapshot']] = issuer.exclusive_file_identity(row['snapshot'])
        check_snapshot_tree(build, snapshots)
        directory_watch.topology(build / 'origin-evidence')
        index = {'schema': 'rocq_certified_main_origin_index_v3', 'verified_certificate': origin,
                 'metadata_snapshots': snapshots, 'all_original_generations_required': True, **FLAGS}
        issuer.durable_json(build / 'origin-index.json', index)
        identity = {'schema': 'rocq_certified_main_extension_identity_v3', 'driver_sha256': SELF_SHA,
            'pinned_helpers': PINNED, 'resource_contract': resource_contract(),
            'request_sha256': sha(build / 'request.json'), 'plan_sha256': args.plan_sha256,
            'source_pins_sha256': args.source_pins_sha256, 'origin_certificate_sha256': args.certificate_sha256,
            'origin_index_sha256': sha(build / 'origin-index.json'), 'runtime': runtime,
            'library_sha256': origin['payload']['library_sha256'], 'tool_sha256': origin['payload']['tool_sha256'],
            'reused_modules': sorted(reused), 'compile_modules': [n for n in order if n not in reused], **FLAGS}
        issuer.durable_json(build / 'identity.json', identity)
        controls = [build / name for name in ('identity.json', 'request.json', 'source-plan.json', 'source-pins.json', 'origin-index.json')]
        controls += [plan_path, pins_path, Path(origin['certificate']), Path(__file__), *[CLOUD / name for name in PINNED]]
        controls = list(dict.fromkeys(controls))
        control_watch = review.Audit()
        for path in controls:
            control_watch.remember(path, metadata=True)
        identity_sha = control_watch.metadata[str(build / 'identity.json')]
        request_sha = control_watch.metadata[str(build / 'request.json')]
        for path in controls[:5]:
            owned[str(path)] = issuer.exclusive_file_identity(path)
        tools = {name: prefix / 'bin' / name for name in ('coqc', 'coqchk', 'coqdep', 'ocamlc')}

        def guard():
            code_guard()
            control_watch.recheck()
            directory_watch.recheck()

        def immutable_guard():
            guard()
            inputs_watch.recheck()
            original_watch.recheck()
            for source, row in snapshots.items():
                if sha(source) != row['sha256'] or sha(row['snapshot']) != row['sha256']:
                    raise RuntimeError('origin evidence snapshot changed')
            for path, identity_row in owned.items():
                issuer.exact(issuer.exclusive_file_identity(path), identity_row, 'owned source/object/control identity')
            issuer.supported_prefix_topology(prefix, origin['payload']['library_sha256'])
            if ext.fresh.libraries(prefix) != origin['payload']['library_sha256']:
                raise RuntimeError('complete selected toolchain inventory changed')
            directory_watch.check_bindings()
            issuer.supported_prefix_topology(prefix, origin['payload']['library_sha256'])

        def execute(label, command, inputs, outputs, policy):
            immutable_guard()
            attempt, receipt = linux_job.run(command, build, build / 'evidence', inputs + controls, outputs,
                policy['timeout_seconds'], policy['rss_cap_bytes'], policy['reserve_bytes'])
            ref = ext.receipt_ref(attempt / 'receipt.json')
            result['commands'].append({'label': label, **ref})
            guard()
            if receipt['status'] != 'command_passed_not_proof_accepted':
                raise RuntimeError(label + ' failed: ' + str(attempt))
            checked = review.Audit()
            review.check_receipt(checked, ref, command, build, inputs + controls, outputs,
                                 origin['payload']['tool_sha256'][Path(command[0]).name], policy)
            checked.recheck()
            immutable_guard()
            return attempt, ref

        dep_inputs = [build / (name + '.v') for name in order]
        dep_policy = profile.runner_policy(120, linux_job.GIB)
        command = [str(tools['coqdep']), '-sort', '-R', '.', 'ConLeche'] + [name + '.v' for name in order]
        attempt, ref = execute('coqdep_sort', command, dep_inputs, [], dep_policy)
        sorted_order = ext.parse_sort((attempt / 'command.log').read_text(), plan)
        issuer.durable_json(build / 'coqdep.json', {'order': sorted_order, **ref})
        command = [str(tools['coqdep']), '-R', '.', 'ConLeche'] + [name + '.v' for name in order]
        attempt, ref = execute('coqdep_adjacency', command, dep_inputs, [], dep_policy)
        adjacency = ext.fresh.dependency_adjacency((attempt / 'command.log').read_text(), entries, build, prefix)
        issuer.durable_json(build / 'dependency-adjacency.json', {'imports': adjacency, **ref})
        for path in (build / 'coqdep.json', build / 'dependency-adjacency.json'):
            control_watch.remember(path, metadata=True)
            owned[str(path)] = issuer.exclusive_file_identity(path)
        for position, name in enumerate(sorted_order):
            guard()
            source, obj = build / (name + '.v'), build / (name + '.vo')
            if sha(source) != entries[name]['sha256'] or sha(sources[name]) != entries[name]['sha256']:
                raise RuntimeError('source changed before copy/compile: ' + name)
            deps = ext.dependencies(name, entries, build)
            marker = {'module': name, 'source_sha256': entries[name]['sha256'], 'dependencies': deps, **FLAGS}
            if name in reused:
                old = origin['payload']['modules'][name]
                for dep in entries[name]['imports']:
                    if deps[dep]['object_sha256'] != origin['payload']['modules'][dep]['object_sha256']:
                        raise RuntimeError('destination prerequisite differs from certified original: ' + name)
                ext.copy_checked(Path(old['object']), obj, old['object_sha256'])
                copied_path = build / 'copies' / (name + '.json')
                issuer.durable_json(copied_path, copy_record(name, origin, build, deps))
                owned[str(copied_path)] = issuer.exclusive_file_identity(copied_path)
                marker.update(kind='reused_main_certificate', object_sha256=old['object_sha256'],
                              copy_receipt=str(copied_path), copy_receipt_sha256=sha(copied_path))
            else:
                policy = profile.compile_policy(name, entries[name]['sha256'])
                inputs = [source] + [build / (dep + '.vo') for dep in entries[name]['imports']]
                command = [str(tools['coqc']), '-q', '-R', '.', 'ConLeche', name + '.v']
                _, ref = execute('compile_' + name, command, inputs, [obj], policy)
                marker.update(kind='compiled', object_sha256=sha(obj), resource_policy=policy, **ref)
            owned[str(obj)] = issuer.exclusive_file_identity(obj)
            marker_path = build / 'compiled' / (name + '.json')
            issuer.durable_json(marker_path, marker)
            owned[str(marker_path)] = issuer.exclusive_file_identity(marker_path)
            print(f'{position + 1}/{len(order)} {name}: {marker["kind"]}', flush=True)

        def closure_guard():
            immutable_guard()
            issuer.exact(verify_origin(args.certificate, args.certificate_sha256, prefix), origin,
                         'complete origin after extension work')
            audit = review.Audit()
            ext.verify_dependency_receipts(plan, build, prefix, controls, origin['payload']['tool_sha256'])
            for filename in ('coqdep.json', 'dependency-adjacency.json'):
                row = audit.json(build / filename)
                command = [str(tools['coqdep'])] + (['-sort'] if filename == 'coqdep.json' else [])
                command += ['-R', '.', 'ConLeche'] + [name + '.v' for name in order]
                review.check_receipt(audit, row, command, build, dep_inputs + controls, [],
                                     origin['payload']['tool_sha256']['coqdep'], dep_policy)
            verify_modules(plan, build, origin, reused, tools, controls, audit)
            expected = {row['snapshot'] for row in snapshots.values()}
            check_snapshot_tree(build, snapshots)
            audit.tree(build / 'origin-evidence', expected)
            audit.files(build / 'evidence', '*/receipt.json', [Path(row['receipt']) for row in result['commands']])
            audit.files(build / 'evidence', '*', [Path(row['receipt']).parent for row in result['commands']], directories=True)
            audit.recheck()
            immutable_guard()
            return audit

        closure_guard()
        command = [str(tools['coqchk']), '-silent', '-o', '-R', '.', 'ConLeche'] + ['ConLeche.' + name for name in targets]
        kernel_inputs = [build / (name + suffix) for name in sorted_order for suffix in ('.v', '.vo')]
        kernel_policy = profile.runner_policy(3600, 16 * linux_job.GIB)
        attempt, ref = execute('recursive_kernel', command, kernel_inputs, [], kernel_policy)
        summary = ext.fresh.kernel_summary((attempt / 'command.log').read_text())
        completed_closure = closure_guard()
        # The kernel's receipt, raw files, path bindings and attempt file set
        # belong to the SAME retained observer as every earlier command.
        review.check_receipt(completed_closure, ref, command, build, kernel_inputs + controls, [],
                             origin['payload']['tool_sha256']['coqchk'], kernel_policy)
        completed_closure.recheck()
        immutable_guard()
        # Keep the completed post-kernel raw-evidence and inventory observer
        # through publication. The earlier pre-kernel attempt set must grow.
        completed_closure.recheck()
        issuer.supported_prefix_topology(prefix, origin['payload']['library_sha256'])
        result.update(status='certified_main_extension_recursive_kernel_check_passed', targets=targets,
            source_modules=len(order), reused_modules=len(reused), compiled_modules=len(order) - len(reused),
            recursive_kernel_checked=True, assumption_categories=summary, kernel_receipt=ref,
            identity_sha256=identity_sha, request_sha256=request_sha,
            plan_sha256=args.plan_sha256, source_pins_sha256=args.source_pins_sha256,
            origin_index_sha256=identity['origin_index_sha256'],
            scope='one-generation certified Main extension execution only; independent correspondence acceptance remains required')
    except BaseException:
        result['exception'] = traceback.format_exc()
        raise
    finally:
        issuer.durable_json(build / RESULT_NAME, result)
    return result

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('certificate', 'plan', 'source-pins', 'prefix', 'build'):
        parser.add_argument('--' + name, type=Path, required=True)
    for name in ('certificate-sha256', 'plan-sha256', 'source-pins-sha256'):
        parser.add_argument('--' + name, required=True)
    parser.add_argument('--source-root', type=Path, action='append', default=[])
    result = run(parser.parse_args())
    print(json.dumps({'status': result['status'], 'source_modules': result['source_modules'],
                      'reused_modules': result['reused_modules'], **FLAGS}, sort_keys=True))

if __name__ == '__main__':
    main()
