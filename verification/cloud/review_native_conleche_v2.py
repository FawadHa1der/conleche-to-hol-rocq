#!/usr/bin/env python3
"""Read-only audit of a completed pinned con-leche default build.

The externally pinned, successful final runner receipt is read first. This
script must not be used against an active attempt. It never launches Lean,
Lake, C compilation or a proof runner, and never acquires a proof lock.
"""
import sys
sys.dont_write_bytecode = True

import argparse
import hashlib
import importlib.util
import json
import math
from pathlib import Path
import re
import shlex
import stat
import tomllib

ROOT = Path(__file__).resolve().parents[2]
CLOUD = ROOT / 'verification/cloud'
PLAN_SHA = 'd6f9aae51ddb4b3b84d184cdbec306ca98c8e6dc3b4114b46ece6f455953ec28'
WORKER_SHA = 'f858d008d70dd93310332ecf31040f1ac9b18c3e8d22e1cbef8e898c65c4af88'
RUNNER_SHA = 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'
EVIDENCE_SHA = 'd64aff2e146cdeee8f11af1d85c46eb8d8847d69efbf90264862847a4f12efaa'
SOURCE_REVIEW_SHA = 'f3f5b0e851cc6287fc915daf20698ec4ea18fe029f0ae9e8af4de7d98bf70068'
EVIDENCE_ROOT = ROOT.parent / '.proof-native/native-core-jobs-v1/conleche'
POLICY = {'timeout_seconds': 28800, 'rss_cap_bytes': 12*1024**3, 'reserve_bytes': 7*1024**3,
          'sampling_seconds': 0.1, 'admission': 'headroom >= RSS cap + reserve',
          'live': 'headroom >= reserve; summed process-group RSS <= cap',
          'warning': 'sampling is not an allocation reservation or hard cgroup limit'}


def require(value, message):
    if not value:
        raise ValueError(message)


def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def read(path):
    return json.loads(Path(path).read_text())


def completed_receipt_gate(receipt):
    require(type(receipt.get('schema')) is int and receipt['schema'] == 1, 'unexpected runner schema')
    require(receipt.get('status') == 'command_passed_not_proof_accepted', 'runner has not completed successfully')
    require(type(receipt.get('exit_code')) is int and receipt['exit_code'] == 0 and
            receipt.get('failure', 'missing') is None, 'failed or incomplete runner')
    require(isinstance(receipt.get('finished_utc'), str) and bool(receipt['finished_utc']), 'runner has no final timestamp')
    require(receipt.get('proof_acceptance') is False and receipt.get('full_port_complete') is False, 'runner overstates acceptance')
    require(receipt.get('runner_sha256') == RUNNER_SHA, 'unexpected runner source')


def completed_phase_gate(phase):
    require(type(phase.get('schema')) is int and phase['schema'] == 1, 'unexpected phase schema')
    require(phase.get('status') == 'default_build_passed_not_port_accepted' and phase.get('phase') == 'conleche', 'phase did not pass')
    require(phase.get('worker_sha256') == WORKER_SHA and phase.get('full_port_complete') is False and
            phase.get('proof_acceptance') is False and 'error' not in phase, 'phase source/acceptance boundary')
    require(type(phase.get('warning_review_required')) is bool, 'warning flag must be a primitive boolean')


def child_exit_gate(command):
    require(type(command.get('exit_code')) is int and command['exit_code'] == 0, 'child command did not return integer exit zero')


def load_module(name, path, digest):
    # Also enforce this for API callers that reset the interpreter flag after
    # importing this auditor. The reviewed helper's nested imports inherit it.
    sys.dont_write_bytecode = True
    require(sha(path) == digest, 'changed reviewed helper: ' + str(path))
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def classify_warning(entry):
    level = entry.get('level')
    text = str(entry.get('message', ''))
    if level == 'error':
        return 'error_requires_failure'
    if 'sorry' in text.lower() and 'declaration uses' in text.lower():
        return 'admitted_declaration_requires_failure'
    return 'warning_requires_human_scope_review'


def classified_warnings(entries):
    # Untrusted trace fields must not override the classification we computed.
    return [{**entry, 'classification': classify_warning(entry)} for entry in entries]


def canonical_receipt_path(receipt_path, evidence_root):
    path, root = Path(receipt_path).absolute(), Path(evidence_root).absolute()
    require(path.name == 'receipt.json', 'select the canonical receipt.json file')
    for item in [*reversed(path.parents), path, *reversed(root.parents), root]:
        require(not item.is_symlink(), 'symlinked receipt/evidence path')
    require(path == path.resolve(strict=True) and root == root.resolve(strict=True), 'noncanonical receipt/evidence path')
    require(path.parent.parent == root, 'receipt is outside the planned evidence root')
    require(re.fullmatch(r'[0-9]{8}T[0-9]{6}-[0-9a-f]{32}', path.parent.name) is not None, 'invalid retained attempt directory')
    require(stat.S_ISREG(path.lstat().st_mode), 'receipt must be a regular file')
    return path


def check_policy(policy):
    require(policy == POLICY, 'resource profile differs')
    for name in ('rss_cap_bytes', 'reserve_bytes'):
        require(type(policy[name]) is int, 'noninteger policy bytes')
    for name in ('timeout_seconds', 'sampling_seconds'):
        require(type(policy[name]) in (int, float) and math.isfinite(policy[name]), 'invalid policy numeric field')


def nonnegative_int(value, name):
    require(type(value) is int and value >= 0, 'invalid nonnegative integer: ' + name)
    return value


def check_memory(memory, expected_paths=None, expected_total=None):
    total = nonnegative_int(memory['host_total_bytes'], 'host total')
    available = nonnegative_int(memory['host_available_bytes'], 'host available')
    require(total > 0 and available <= total, 'invalid host memory bounds')
    if expected_total is not None:
        require(total == expected_total, 'host total changed')
    hierarchy = memory['cgroups']
    require(isinstance(hierarchy, list) and bool(hierarchy), 'empty visible cgroup hierarchy')
    paths, headroom = [], available
    for row in hierarchy:
        name = row['path']
        require(type(name) is str and str(Path(name)) == name and '..' not in Path(name).parts,
                'invalid visible cgroup path')
        path = Path(name)
        require(path == Path('/sys/fs/cgroup') or Path('/sys/fs/cgroup') in path.parents, 'cgroup outside visible root')
        if paths:
            require(Path(paths[-1]).parent == path, 'nonancestor cgroup sequence')
        paths.append(name)
        usage = nonnegative_int(row['usage_bytes'], 'cgroup usage')
        limits = row['limits_bytes']
        require(set(limits) == {'memory.max', 'memory.high'}, 'incomplete cgroup limit fields')
        for name, value in limits.items():
            if value is not None:
                limit = nonnegative_int(value, name)
                headroom = min(headroom, max(0, limit-usage))
        events = row['events']
        require(isinstance(events, dict) and {'oom', 'oom_kill'} <= set(events), 'incomplete cgroup events')
        for name, value in events.items():
            require(type(name) is str, 'invalid event name')
            nonnegative_int(value, 'cgroup event ' + name)
    require(paths[-1] == '/sys/fs/cgroup', 'visible hierarchy omits root')
    if expected_paths is not None:
        require(paths == expected_paths, 'cgroup visibility changed')
    require(nonnegative_int(memory['effective_headroom_bytes'], 'effective headroom') == headroom,
            'reported headroom differs from visible host/cgroup accounting')
    return headroom, paths, total


def verify_anchored_command(evidence, receipt_path, receipt_sha, receipt):
    require(receipt_path.name == 'receipt.json', 'canonical receipt required')
    entry = evidence.command_record('native_conleche_default', receipt_path.parent, receipt)
    require(entry['receipt_sha256'] == receipt_sha, 'helper receipt is not the selected anchor')
    verified = evidence.verify_command(entry, RUNNER_SHA)
    require(verified == receipt and sha(receipt_path) == receipt_sha, 'helper verified a different receipt')
    request = read(receipt_path.parent/'request.json')
    require(request['policy'] == receipt['policy'], 'anchored policy differs from raw request')
    check_policy(request['policy'])


def check_oom_frame(before, after):
    require([r['path'] for r in before['cgroups']] == [r['path'] for r in after['cgroups']], 'cgroup visibility changed')
    for initial, current in zip(before['cgroups'], after['cgroups']):
        for event in ('oom', 'oom_kill', 'oom_group_kill'):
            old, new = initial['events'], current['events']
            require((event in old) == (event in new), 'OOM event field visibility changed')
            if event in old:
                require(old[event] == new[event], 'visible OOM event')


def check_sample_history(samples, admission, elapsed):
    require(isinstance(samples, list) and bool(samples), 'empty resource sample history')
    require(type(elapsed) in (int, float) and math.isfinite(elapsed) and 0 <= elapsed <= 28800, 'invalid elapsed time')
    previous = 0
    for sample in samples:
        current = sample['elapsed_seconds']
        require(type(current) in (int, float) and math.isfinite(current) and previous <= current <= elapsed,
                'sample time is unordered or exceeds completed elapsed time')
        check_oom_frame(admission, sample['memory'])
        previous = current


def audit(receipt_path, receipt_sha):
    # No phase/build/library read occurs before this finalized outer anchor.
    receipt_path = canonical_receipt_path(receipt_path, EVIDENCE_ROOT)
    require(sha(receipt_path) == receipt_sha, 'final runner receipt digest differs')
    receipt = read(receipt_path)
    completed_receipt_gate(receipt)
    plan_path = CLOUD / 'native-core-build-plan-v1.json'
    require(sha(plan_path) == PLAN_SHA, 'reviewed build plan changed')
    plan = read(plan_path)
    phase_plan = next(row for row in plan['phases'] if row['phase'] == 'conleche')
    worker_path = Path(plan['worker']['frozen'])
    worker = load_module('frozen_native_worker', worker_path, WORKER_SHA)
    sys.path.insert(0, str(CLOUD))
    require(sha(CLOUD / 'linux_job.py') == RUNNER_SHA, 'runner file changed')
    evidence = load_module('frozen_execution_evidence', CLOUD / 'hol_evidence.py', EVIDENCE_SHA)
    argv = phase_plan['command_argv']
    separator = argv.index('--')
    outer = argv[3:separator]
    child = argv[separator+1:]
    options = {}
    for index in range(0, len(outer), 2):
        options.setdefault(outer[index], []).append(outer[index+1])
    require(Path(options['--evidence'][0]) == EVIDENCE_ROOT, 'planned evidence root differs')
    require(receipt['command'] == child and receipt['cwd'] == options['--cwd'][0], 'actual worker command differs from plan')
    require(set(receipt['inputs']) == {str(Path(p).resolve()) for p in options['--input']}, 'runner input set differs')
    source_review_path = CLOUD / 'native-core-worker-independent-review-v1.json'
    require(sha(source_review_path) == SOURCE_REVIEW_SHA, 'frozen source review changed')
    reviewed_phase = next(row for row in read(source_review_path)['phases'] if row['phase'] == 'conleche')
    expected_input_hashes = {str(Path(p).resolve()): digest for p,digest in reviewed_phase['command_inputs_sha256'].items()}
    require(receipt['inputs'] == expected_input_hashes, 'actual inputs differ from reviewed source/tool/interpreter pins')
    require(set(receipt['expected_outputs']) == set(options['--output']), 'runner output set differs')
    check_policy(receipt['policy'])
    verify_anchored_command(evidence, receipt_path, receipt_sha, receipt)
    output = Path(child[child.index('--output')+1])
    phase_path, artifact_path = output / 'phase.json', output / 'artifacts.json'
    require(set(receipt['outputs']) == {str(phase_path), str(artifact_path)}, 'unexpected final output locations')
    phase, artifacts = read(phase_path), read(artifact_path)
    completed_phase_gate(phase)
    require(phase['artifact_inventory_sha256'] == sha(artifact_path), 'artifact inventory linkage')
    require(phase['runner'] == {'parent_pid': receipt['leader']['ppid'], 'runner_sha256': RUNNER_SHA,
                              'reserve_gib': 7.0, 'rss_gib': 12.0, 'timeout_seconds': 28800.0}, 'worker parent guard differs')
    proof = Path(child[child.index('--proof-root')+1])
    project = proof / 'native-builds/v1/con-leche'
    native = proof / 'native-tools'
    profile = worker.PROFILES['conleche']
    prefix = native / 'lean' / profile['directory']
    source_path = CLOUD / 'evidence/native-staging-v1/con-leche-source-inventory.json'
    tool_evidence = CLOUD / 'evidence/native-toolchain-v1' / worker.INSTALL_DIRECTORY
    source = worker.load_json_bytes(source_path, profile['source_sha'])
    installation = worker.load_json_bytes(tool_evidence/'receipt.json', worker.INSTALL_RECEIPT_SHA)
    tools = worker.load_json_bytes(tool_evidence/'conleche-inventory.json.gz', profile['tool_inventory_sha'], compressed=True)
    source_now = {'project': worker.verify_source(project, source, profile)}
    require(phase['source_before'] == phase['source_after'] == source_now, 'source bytes/revision/metadata changed')
    require((project/'lean-toolchain').read_text().strip() == profile['toolchain'], 'toolchain selector changed')
    require(read(project/'lake-manifest.json')['packages'] == [], 'unexpected package dependency')
    expected = worker.expected_targets(tomllib.loads((project/'lakefile.toml').read_text()), source, profile['targets'])
    require(len(expected['modules']) == 10 and len(expected['required_files']) == 41, 'default target expansion differs')
    require(phase['expected_targets'] == profile['targets'] and phase['expected_artifacts'] == expected, 'recorded target contract differs')
    distribution_now = worker.verify_distribution(native, 'conleche', profile, tools, installation)
    require(phase['tool_before'] == phase['tool_after'] == distribution_now, 'tool bytes/inventory changed')
    wrapper = output/'bin/cc'
    wanted_wrapper = '#!/bin/sh\nexec '+shlex.quote(str(prefix/'bin/clang'))+' --no-default-config -isystem '+shlex.quote(str(prefix/'include/clang'))+' "$@"\n'
    require(wrapper.read_text() == wanted_wrapper and sha(wrapper) == phase['compiler_wrapper_sha256'], 'compiler wrapper changed')
    expected_environment = {
        'PATH': ':'.join(map(str, [output/'bin', prefix/'bin', Path(child[0]).parent, Path('/usr/bin'), Path('/bin')])),
        'HOME': str(output/'home'), 'TMPDIR': str(output/'tmp'), 'XDG_CACHE_HOME': str(output/'cache'),
        'XDG_CONFIG_HOME': str(output/'config'), 'LANG': 'C.UTF-8', 'LC_ALL': 'C.UTF-8', 'LEAN_NUM_THREADS': '1',
        'LAKE_COLD': '1', 'LAKE_ARTIFACT_CACHE': 'false', 'LAKE_RESTORE_ARTIFACTS': 'false',
        'LAKE_CACHE_DIR': str(output/'cache/lake'), 'CLANG_NO_DEFAULT_CONFIG': '1', 'CC': str(wrapper),
        'GIT_CONFIG_NOSYSTEM': '1', 'PYTHONDONTWRITEBYTECODE': '1'}
    require(phase['environment'] == expected_environment, 'build environment differs')
    require(len(phase['commands']) == 2, 'build/freshness command pair incomplete')
    log_warnings = []
    for command, name, flags in zip(phase['commands'], ['build', 'freshness'],
                                  [['--no-cache', '--rehash', '--verbose'], ['--no-cache', '--no-build', '--rehash']]):
        require(command['argv'] == [str(prefix/'bin/lake'), *flags, 'build', *profile['targets']], 'default/freshness argv differs')
        child_exit_gate(command)
        require(command['cwd'] == str(project) and command['log'] == name+'.log', 'command result differs')
        require(sha(output/command['log']) == command['log_sha256'], 'command log changed')
        for line_number, line in enumerate((output/command['log']).read_text().splitlines(), 1):
            if re.search(r'(?:^|\s)(?:warning|error):', line, re.I):
                log_warnings.append({'log': command['log'], 'line': line_number, 'text': line})
            require(not ('declaration uses' in line.lower() and 'sorry' in line.lower()), 'admission warning in actual log')
    # Rehash every artifact and enforce authentic fresh trace/default facets.
    current = worker.inspect_outputs(project, expected, 'conleche')
    require(current == artifacts and not current['missing_expected_files'], 'output inventory/traces changed or incomplete')
    require(phase['warning_review_required'] == bool(current['warnings_and_errors']), 'warning flag differs')
    warnings = classified_warnings(current['warnings_and_errors'])
    require(not any(r['classification'] != 'warning_requires_human_scope_review' for r in warnings), 'error/admitted declaration detected')

    attempt = receipt_path.parent
    admission, final = read(attempt/'admission.json'), read(attempt/'final-memory.json')
    samples = [json.loads(line) for line in (attempt/'samples.jsonl').read_text().splitlines()]
    admitted_headroom, cgroup_paths, host_total = check_memory(admission)
    check_memory(final, cgroup_paths, host_total)
    require(admitted_headroom >= 19*1024**3, 'insufficient admission headroom')
    nonnegative_int(receipt['sampled_peak_group_rss_bytes'], 'receipt RSS')
    nonnegative_int(receipt['minimum_headroom_bytes'], 'receipt minimum headroom')
    require(type(receipt['elapsed_seconds']) in (int, float) and math.isfinite(receipt['elapsed_seconds']) and
            0 <= receipt['elapsed_seconds'] <= 28800, 'invalid elapsed time')
    check_sample_history(samples, admission, receipt['elapsed_seconds'])
    for name in ('pid', 'ppid', 'pgrp', 'start_ticks'):
        nonnegative_int(receipt['leader'][name], 'leader ' + name)
    require(receipt['leader']['pid'] > 0 and receipt['leader']['pgrp'] == receipt['leader']['pid'], 'invalid leader group')
    for sample in samples:
        check_memory(sample['memory'], cgroup_paths, host_total)
        require(type(sample['elapsed_seconds']) in (int, float) and math.isfinite(sample['elapsed_seconds']) and
                0 <= sample['elapsed_seconds'] <= 28800, 'invalid sample time')
        require(isinstance(sample['members'], list), 'invalid process members')
        identities = set()
        for member in sample['members']:
            for name in ('pid', 'ppid', 'pgrp', 'start_ticks', 'rss_bytes'):
                nonnegative_int(member[name], 'member ' + name)
            require(member['pid'] > 0 and (member['pid'], member['start_ticks']) not in identities, 'duplicate/invalid process identity')
            identities.add((member['pid'], member['start_ticks']))
    require(receipt['sampled_peak_group_rss_bytes'] == max([0]+[sum(p['rss_bytes'] for p in s['members']) for s in samples]), 'RSS summary differs')
    require(receipt['minimum_headroom_bytes'] == min([admission['effective_headroom_bytes']]+[s['memory']['effective_headroom_bytes'] for s in samples]), 'headroom summary differs')
    require(receipt['elapsed_seconds'] <= 28800, 'timeout exceeded')
    for sample in samples:
        require(sum(p['rss_bytes'] for p in sample['members']) <= 12*1024**3, 'sample RSS exceeded')
        require(sample['memory']['effective_headroom_bytes'] >= 7*1024**3, 'sample reserve violated')
        require(all(p['pgrp'] == receipt['leader']['pid'] for p in sample['members']), 'foreign process group')
        require(sample['elapsed_seconds'] <= 28800, 'sample timeout exceeded')
    check_oom_frame(admission, final)
    # A completed receipt can remain unchanged while files mutate later; rebind
    # final receipts/logs after the long artifact/distribution reads as well.
    require(sha(receipt_path) == receipt_sha and sha(phase_path) == receipt['outputs'][str(phase_path)] and
            sha(artifact_path) == receipt['outputs'][str(artifact_path)], 'final evidence changed during review')
    for command in phase['commands']:
        require(sha(output/command['log']) == command['log_sha256'], 'log changed during review')
    for path,digest in {plan_path: PLAN_SHA, worker_path: WORKER_SHA, CLOUD/'linux_job.py': RUNNER_SHA,
                        CLOUD/'hol_evidence.py': EVIDENCE_SHA, source_review_path: SOURCE_REVIEW_SHA}.items():
        require(sha(path) == digest, 'reviewed control changed during audit')
    return {
        'schema': 'native_conleche_completed_phase_audit_v2',
        'status': 'completed_build_integrity_verified_warning_review_pending' if warnings or log_warnings else 'completed_build_integrity_verified_no_warnings',
        'scope': 'Pinned upstream con-leche default targets only; no generator/fixtures/con-agua/native correspondence/full port claim',
        'receipt': str(receipt_path), 'receipt_sha256': receipt_sha, 'phase_sha256': sha(phase_path),
        'artifacts_sha256': sha(artifact_path), 'worker_sha256': WORKER_SHA, 'runner_sha256': RUNNER_SHA,
        'plan_sha256': PLAN_SHA, 'source_review_sha256': SOURCE_REVIEW_SHA, 'review_script_sha256': sha(__file__),
        'exact_default_targets': profile['targets'], 'explicit_module_roots': len(expected['modules']),
        'required_artifacts': len(expected['required_files']),
        'all_artifact_files_rehashed': {name: len(files) for name,files in current['files'].items()},
        'source_before_after_and_current_exact': source_now,
        'selected_tool_before_after_and_current_exact': distribution_now,
        'fresh_traces_and_no_build_rehash_command_checked': True,
        'resource_samples_checked': len(samples), 'sampled_peak_group_rss_bytes': receipt['sampled_peak_group_rss_bytes'],
        'minimum_effective_headroom_bytes': receipt['minimum_headroom_bytes'], 'elapsed_seconds': receipt['elapsed_seconds'],
        'warnings': warnings, 'raw_log_warning_lines': log_warnings, 'warning_review_complete': not bool(warnings or log_warnings),
        'compiler_or_proof_tool_invoked_by_reviewer': False, 'proof_lock_acquired_by_reviewer': False,
        'proof_acceptance': False, 'full_port_complete': False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--receipt', type=Path, required=True)
    parser.add_argument('--receipt-sha256', required=True)
    parser.add_argument('--report', type=Path, required=True)
    args = parser.parse_args()
    require(not args.report.exists(), 'use a new report path')
    report = audit(args.receipt, args.receipt_sha256)
    with args.report.open('x') as out:
        json.dump(report, out, indent=2, sort_keys=True)
        out.write('\n')
    print(json.dumps({'path': str(args.report), 'sha256': sha(args.report), 'status': report['status'],
                      'warning_count': len(report['warnings']), 'artifact_counts': report['all_artifact_files_rehashed']}))


if __name__ == '__main__':
    main()
