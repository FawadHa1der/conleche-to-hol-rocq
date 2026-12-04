#!/usr/bin/env python3
"""Read-only audit of a completed pinned con-leche default build.

The externally pinned, successful final runner receipt is read first. This
script must not be used against an active attempt. It never launches Lean,
Lake, C compilation or a proof runner, and never acquires a proof lock.
"""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import shlex
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[2]
CLOUD = ROOT / 'verification/cloud'
PLAN_SHA = 'd6f9aae51ddb4b3b84d184cdbec306ca98c8e6dc3b4114b46ece6f455953ec28'
WORKER_SHA = 'f858d008d70dd93310332ecf31040f1ac9b18c3e8d22e1cbef8e898c65c4af88'
RUNNER_SHA = 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'
EVIDENCE_SHA = 'd64aff2e146cdeee8f11af1d85c46eb8d8847d69efbf90264862847a4f12efaa'
SOURCE_REVIEW_SHA = 'f3f5b0e851cc6287fc915daf20698ec4ea18fe029f0ae9e8af4de7d98bf70068'


def require(value, message):
    if not value:
        raise ValueError(message)


def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def read(path):
    return json.loads(Path(path).read_text())


def completed_receipt_gate(receipt):
    require(receipt.get('status') == 'command_passed_not_proof_accepted', 'runner has not completed successfully')
    require(receipt.get('exit_code') == 0 and receipt.get('failure', 'missing') is None, 'failed or incomplete runner')
    require(isinstance(receipt.get('finished_utc'), str) and bool(receipt['finished_utc']), 'runner has no final timestamp')
    require(receipt.get('proof_acceptance') is False and receipt.get('full_port_complete') is False, 'runner overstates acceptance')
    require(receipt.get('runner_sha256') == RUNNER_SHA, 'unexpected runner source')


def load_module(name, path, digest):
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


def audit(receipt_path, receipt_sha):
    # No phase/build/library read occurs before this finalized outer anchor.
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
    require(receipt['command'] == child and receipt['cwd'] == options['--cwd'][0], 'actual worker command differs from plan')
    require(set(receipt['inputs']) == {str(Path(p).resolve()) for p in options['--input']}, 'runner input set differs')
    source_review_path = CLOUD / 'native-core-worker-independent-review-v1.json'
    require(sha(source_review_path) == SOURCE_REVIEW_SHA, 'frozen source review changed')
    reviewed_phase = next(row for row in read(source_review_path)['phases'] if row['phase'] == 'conleche')
    expected_input_hashes = {str(Path(p).resolve()): digest for p,digest in reviewed_phase['command_inputs_sha256'].items()}
    require(receipt['inputs'] == expected_input_hashes, 'actual inputs differ from reviewed source/tool/interpreter pins')
    require(set(receipt['expected_outputs']) == set(options['--output']), 'runner output set differs')
    policy = receipt['policy']
    require(policy['rss_cap_bytes'] == 12*1024**3 and policy['reserve_bytes'] == 7*1024**3 and
            policy['timeout_seconds'] == 28800 and policy['sampling_seconds'] == 0.1, 'resource profile differs')
    entry = evidence.command_record('native_conleche_default', receipt_path.parent, receipt)
    evidence.verify_command(entry, RUNNER_SHA)
    output = Path(child[child.index('--output')+1])
    phase_path, artifact_path = output / 'phase.json', output / 'artifacts.json'
    require(set(receipt['outputs']) == {str(phase_path), str(artifact_path)}, 'unexpected final output locations')
    phase, artifacts = read(phase_path), read(artifact_path)
    require(phase.get('status') == 'default_build_passed_not_port_accepted' and phase.get('phase') == 'conleche', 'phase did not pass')
    require(phase.get('worker_sha256') == WORKER_SHA and phase.get('full_port_complete') is False and
            phase.get('proof_acceptance') is False and 'error' not in phase, 'phase source/acceptance boundary')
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
        require(command['cwd'] == str(project) and command['exit_code'] == 0 and command['log'] == name+'.log', 'command result differs')
        require(sha(output/command['log']) == command['log_sha256'], 'command log changed')
        for line_number, line in enumerate((output/command['log']).read_text().splitlines(), 1):
            if re.search(r'(?:^|\s)(?:warning|error):', line, re.I):
                log_warnings.append({'log': command['log'], 'line': line_number, 'text': line})
            require(not ('declaration uses' in line.lower() and 'sorry' in line.lower()), 'admission warning in actual log')
    # Rehash every artifact and enforce authentic fresh trace/default facets.
    current = worker.inspect_outputs(project, expected, 'conleche')
    require(current == artifacts and not current['missing_expected_files'], 'output inventory/traces changed or incomplete')
    require(phase['warning_review_required'] == bool(current['warnings_and_errors']), 'warning flag differs')
    warnings = [{'classification': classify_warning(row), **row} for row in current['warnings_and_errors']]
    require(not any(r['classification'] != 'warning_requires_human_scope_review' for r in warnings), 'error/admitted declaration detected')

    attempt = receipt_path.parent
    admission, final = read(attempt/'admission.json'), read(attempt/'final-memory.json')
    samples = [json.loads(line) for line in (attempt/'samples.jsonl').read_text().splitlines()]
    require(admission['effective_headroom_bytes'] >= 19*1024**3, 'insufficient admission headroom')
    require(receipt['sampled_peak_group_rss_bytes'] == max([0]+[sum(p['rss_bytes'] for p in s['members']) for s in samples]), 'RSS summary differs')
    require(receipt['minimum_headroom_bytes'] == min([admission['effective_headroom_bytes']]+[s['memory']['effective_headroom_bytes'] for s in samples]), 'headroom summary differs')
    require(receipt['elapsed_seconds'] <= 28800, 'timeout exceeded')
    for sample in samples:
        require(sum(p['rss_bytes'] for p in sample['members']) <= 12*1024**3, 'sample RSS exceeded')
        require(sample['memory']['effective_headroom_bytes'] >= 7*1024**3, 'sample reserve violated')
        require(all(p['pgrp'] == receipt['leader']['pid'] for p in sample['members']), 'foreign process group')
        require(sample['elapsed_seconds'] <= 28800, 'sample timeout exceeded')
    require([r['path'] for r in admission['cgroups']] == [r['path'] for r in final['cgroups']], 'cgroup visibility changed')
    for before, after in zip(admission['cgroups'], final['cgroups']):
        for event in ('oom', 'oom_kill', 'oom_group_kill'):
            require(before['events'].get(event, 0) == after['events'].get(event, 0), 'visible OOM event')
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
        'schema': 'native_conleche_completed_phase_audit_v1',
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
