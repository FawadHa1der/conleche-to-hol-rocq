#!/usr/bin/env python3
"""Fresh copies and a NEW kernel certificate for an anchored failed Main prefix.

No resume, compilation, old successful-Main result or future reuse authority.
Prepare and execute are distinct; execute requires reviewed request/preflight
hashes and an isolated dedicated interpreter. No command runs on import.
"""
import sys
sys.dont_write_bytecode = True
from pathlib import Path
import argparse
import hashlib
import json
import os
import signal
import threading
import traceback

CLOUD = Path(__file__).resolve().parent
COMMON_SHA = 'e29444b642f49d15ecfc71e6d59ec28da6a77dad09b7bffb362c5f870d8d0b71'
def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()
SELF_SHA = sha(__file__)
if sha(CLOUD / 'rocq_failed_main_prefix_common_v4.py') != COMMON_SHA:
    raise RuntimeError('pinned failed-prefix validators changed')
if str(CLOUD) not in sys.path:
    sys.path.insert(0, str(CLOUD))
import rocq_failed_main_prefix_common_v4 as common
linux_job = common.old.linux_job

def code_guard():
    if sha(__file__) != SELF_SHA or sha(CLOUD / 'rocq_failed_main_prefix_common_v4.py') != COMMON_SHA:
        common.fail('failed-prefix producer/common changed')
    common.code_guard()

def write(path, value):
    common.old.partial.write_json(path, value)

def prepare(origin_spec_path, origin_spec_sha, destination):
    code_guard()
    common.anchor(origin_spec_sha)
    origin_spec_path = Path(origin_spec_path).absolute()
    input_audit = common.Audit()
    spec = input_audit.json(origin_spec_path, origin_spec_sha)
    info, original_audit = common.verify_failed_origin(spec)
    build = Path(destination).absolute()
    if build != build.resolve() or build.exists() or build.is_symlink():
        common.fail('fresh canonical absent destination required; no resume/relocation')
    for path in (info['build'], info['prefix'], info['origin']['build'], info['origin']['original_build']):
        root = Path(path)
        if build.is_relative_to(root) or root.is_relative_to(build):
            common.fail('fresh generation overlaps original proof tree or toolchain')
    # All validations before this point are read-only. Do not alter the failed build.
    build.mkdir(parents=False, exist_ok=False)
    try:
        for directory in ('copies', 'runtime-home', 'runtime-tmp'):
            (build / directory).mkdir(mode=0o700 if directory.startswith('runtime-') else 0o755)
        common.ext.copy_checked(origin_spec_path, build / 'origin-spec.json', origin_spec_sha)
        interpreter = common.pin(Path(sys.executable).resolve(strict=True))
        environment = common.environment_manifest(Path(info['prefix']), build, info, SELF_SHA, interpreter, input_audit)
        write(build / 'runtime-environment.json', environment)
        request = {'schema': 'rocq_failed_main_prefix_request_v4', 'build': str(build),
                   'origin_spec': {'path': str(origin_spec_path), 'sha256': origin_spec_sha},
                   'environment_sha256': sha(build / 'runtime-environment.json'),
                   'producer_sha256': SELF_SHA, 'common_sha256': COMMON_SHA, **common.FLAGS}
        write(build / 'request.json', request)
        for name in info['subset_plan']['order']:
            for suffix, key in (('.v', 'source_sha256'), ('.vo', 'object_sha256')):
                common.ext.copy_checked(Path(info['build']) / (name + suffix), build / (name + suffix), info['modules'][name][key])
            write(build / 'copies' / (name + '.json'), common.copy_record(name, info, build, origin_spec_sha))
        snapshots = common.ext.snapshot_origin(info, build)
        write(build / 'origin-info.json', info)
        write(build / 'source-plan.json', info['subset_plan'])
        write(build / 'origin-index.json', snapshots)
        write(build / 'copy-manifest.json', {n: sha(build / 'copies' / (n + '.json')) for n in info['modules']})
        write(build / 'preflight.json', common.preflight_record(build, sha(build / 'request.json'), request, info))
        request_sha, preflight_sha = sha(build / 'request.json'), sha(build / 'preflight.json')
        actual, audit = common.verify_prepared(build, request_sha, preflight_sha, SELF_SHA)
        common.exact(actual['info'], info, 'unchanged preparation origin')
        code_guard(); original_audit.recheck(); input_audit.recheck(); audit.recheck()
        common.issuer.supported_prefix_topology(Path(info['prefix']), info['library_sha256'])
        return {'status': 'prepared_no_kernel_execution', 'build': str(build),
                'request': {'path': str(build / 'request.json'), 'sha256': request_sha},
                'preflight': {'path': str(build / 'preflight.json'), 'sha256': preflight_sha}, **common.FLAGS}
    except BaseException:
        write(build / 'preparation-failure.json', {'schema': 'rocq_failed_main_prefix_preparation_failure_v4',
              'exception': traceback.format_exc(), 'producer_sha256': SELF_SHA, **common.FLAGS})
        raise

def dedicated_context(environment):
    if not sys.flags.isolated or threading.active_count() != 1:
        common.fail('execute requires isolated dedicated single-thread Python')
    # Imported frozen source installs no handlers. Do not permit user callbacks
    # between the environment assertion and the runner's inherited-env spawn.
    for number in signal.valid_signals():
        if number in (signal.SIGKILL, signal.SIGSTOP):
            continue
        handler = signal.getsignal(number)
        if handler not in (None, signal.SIG_DFL, signal.SIG_IGN, signal.default_int_handler):
            common.fail('custom signal callback unsupported during proof execution')
    interpreter = environment['producer_interpreter']
    if str(Path(sys.executable).resolve(strict=True)) != interpreter['path'] or sha(interpreter['path']) != interpreter['sha256']:
        common.fail('execute Python interpreter differs from reviewed environment')

def final_generation_inventory(audit, build, prepared):
    names = set(common.CONTROL_NAMES) | {'copies', 'origin-evidence', 'runtime-home', 'runtime-tmp',
            'evidence', 'environment-applications', 'environment-results'}
    names |= {name + suffix for name in prepared['info']['modules'] for suffix in ('.v', '.vo')}
    if {p.name for p in build.iterdir()} != names:
        common.fail('exact new generation top-level inventory differs before publication')
    audit.topology(build)
    for path in build.rglob('*'):
        if path.is_file():
            common.owned(path, audit)

def execute(build, request_sha, preflight_sha):
    code_guard()
    build = Path(build).absolute()
    result_path = build / 'failed-main-prefix-result.json'
    if any((build / name).exists() or (build / name).is_symlink() for name in ('evidence', 'environment-applications', 'environment-results', result_path.name, 'preparation-failure.json')):
        common.fail('one-shot execution only; previous/partial attempt is not resumable')
    prepared, original = common.verify_prepared(build, request_sha, preflight_sha, SELF_SHA)
    result = {'schema': 'rocq_failed_main_prefix_kernel_result_v4', 'status': 'not_passed',
              'producer_sha256': SELF_SHA, 'common_sha256': COMMON_SHA,
              'request_sha256': request_sha, 'preflight_sha256': preflight_sha, 'commands': [],
              'coqdep_sort_order': None, **common.FLAGS}
    saved_environment = dict(os.environ)
    try:
        common.reject_overrides()
        dedicated_context(prepared['environment'])
        os.environ.clear()
        os.environ.update(prepared['environment']['environment'])
        for name in ('environment-applications', 'environment-results'):
            (build / name).mkdir(exist_ok=False)
        retained = common.Audit()
        for label in common.ROLES:
            code_guard(); original.recheck(); common.check_environment(prepared['environment'])
            app = build / 'environment-applications' / (label + '.json')
            write(app, common.application_record(label, prepared, request_sha, preflight_sha))
            command, inputs, limits = common.command_spec(label, prepared)
            # No shell, wrapper or ambient PATH lookup. Frozen runner inherits
            # exactly the manifest mapping checked immediately before/after.
            common.check_environment(prepared['environment'])
            attempt, receipt = linux_job.run(command, build, build / 'evidence', inputs + [app], [],
                limits['timeout_seconds'], limits['rss_cap_bytes'], limits['reserve_bytes'])
            row = {'label': label, **common.ext.receipt_ref(attempt / 'receipt.json')}
            result['commands'].append(row)
            common.check_environment(prepared['environment']); code_guard(); original.recheck()
            if receipt.get('status') != 'command_passed_not_proof_accepted':
                common.fail('new command did not pass: ' + label)
            tool = 'coqchk' if label == 'recursive_kernel' else 'coqdep'
            common.check_new_receipt(retained, row, command, build, inputs + [app], [], prepared['info']['tool_sha256'][tool], limits)
            write(build / 'environment-results' / (label + '.json'), {
                'schema': 'rocq_failed_main_prefix_environment_result_v4', 'label': label,
                'application_sha256': sha(app), 'receipt': row['receipt'], 'receipt_sha256': row['receipt_sha256'],
                'environment_sha256': prepared['request']['environment_sha256'], 'post_environment_unchanged': True, **common.FLAGS})
            text = (attempt / 'command.log').read_text()
            if label == 'coqdep_sort':
                # Validate exact closure and all edges, not a historical tie order.
                result['coqdep_sort_order'] = common.ext.parse_sort(text, prepared['info']['subset_plan'])
            elif label == 'coqdep_adjacency':
                common.ext.fresh.dependency_adjacency(text, prepared['info']['subset_plan']['modules'], build, Path(prepared['info']['prefix']))
            else:
                common.ext.fresh.kernel_summary(text)
            retained.recheck()
        after, completed = common.verify_prepared(build, request_sha, preflight_sha, SELF_SHA)
        common.exact(after, prepared, 'full before/after prepared generation')
        summary = common.verify_commands(after, request_sha, preflight_sha, result['commands'], completed)
        common.exact(result['coqdep_sort_order'], summary['coqdep_sort_order'], 'actual new sort replay')
        common.merge_audit(completed, retained)
        final_generation_inventory(completed, build, after)
        code_guard(); common.check_environment(prepared['environment']); original.recheck()
        # Last combined byte/alias/file-set pass includes the NEW kernel raw
        # evidence, not just its detached result reference.
        completed.recheck()
        common.issuer.supported_prefix_topology(Path(prepared['info']['prefix']), prepared['info']['library_sha256'])
        result.update(status='new_closed_prefix_recursive_kernel_passed',
                      boundary=prepared['info']['boundary'], module_count=len(prepared['info']['modules']),
                      assumption_categories=summary['assumption_categories'], recursive_kernel_checked=True,
                      environment_sha256=prepared['request']['environment_sha256'])
    except BaseException:
        result['exception'] = traceback.format_exc()
    finally:
        os.environ.clear(); os.environ.update(saved_environment)
    write(result_path, result)
    return result

def main_entry():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='phase', required=True)
    p = sub.add_parser('prepare')
    p.add_argument('--origin-spec', type=Path, required=True)
    p.add_argument('--origin-spec-sha256', required=True)
    p.add_argument('--build', type=Path, required=True)
    p = sub.add_parser('execute')
    p.add_argument('--build', type=Path, required=True)
    p.add_argument('--request-sha256', required=True)
    p.add_argument('--preflight-sha256', required=True)
    args = parser.parse_args()
    if args.phase == 'prepare':
        result = prepare(args.origin_spec, args.origin_spec_sha256, args.build)
    else:
        result = execute(args.build, args.request_sha256, args.preflight_sha256)
    print(json.dumps(result, sort_keys=True))
    return 0 if result['status'] in ('prepared_no_kernel_execution', 'new_closed_prefix_recursive_kernel_passed') else 1

if __name__ == '__main__':
    raise SystemExit(main_entry())
