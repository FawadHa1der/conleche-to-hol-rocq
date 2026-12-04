#!/usr/bin/env python3
"""Read-only review of one completed, externally anchored con-agua native phase.

Source-only preparation is permitted before completion. Actual audit is gated
on the finalized runner receipt and never invokes Lean/Lake/compilers or locks.
Only the pinned worker's read-only Git probes are used during an actual audit.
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
import tomllib

ROOT = Path(__file__).resolve().parents[2]
CLOUD = ROOT / 'verification/cloud'
COMMON_SHA = 'df7e701cee75170e43471118bd8307778a8b910861f3453c219cb3e6225e62dc'

def require(value, message):
    if not value:
        raise ValueError(message)

def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

SELF_SHA = sha(__file__)
COMMON_PATH = CLOUD / 'review_native_conleche_v2.py'

def code_guard():
    require(sha(__file__) == SELF_SHA, 'con-agua auditor changed')
    require(sha(COMMON_PATH) == COMMON_SHA, 'reviewed common auditor changed')

code_guard()
_spec = importlib.util.spec_from_file_location('pinned_native_conleche_common', COMMON_PATH)
common = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(common)
code_guard()
PLAN_SHA, WORKER_SHA, RUNNER_SHA = common.PLAN_SHA, common.WORKER_SHA, common.RUNNER_SHA
EVIDENCE_SHA, SOURCE_REVIEW_SHA = common.EVIDENCE_SHA, common.SOURCE_REVIEW_SHA
load_module = common.load_module
completed_receipt_gate = common.completed_receipt_gate
child_exit_gate = common.child_exit_gate
canonical_receipt_path = common.canonical_receipt_path
nonnegative_int = common.nonnegative_int
check_memory = common.check_memory
check_oom_frame = common.check_oom_frame
classified_warnings = common.classified_warnings
EVIDENCE_ROOT = ROOT.parent / '.proof-native/native-core-jobs-v1/conagua'
TARGETS = ['ConAgua', 'ConAguaAsm', 'ConLeche', 'ConRonArena', 'ConRonBridge']
POLICY = {**common.POLICY, 'timeout_seconds': 43200, 'rss_cap_bytes': 16*1024**3}

def anchor(value):
    require(type(value) is str and re.fullmatch('[0-9a-f]{64}', value) is not None,
            'explicit lowercase SHA256 anchor required')

def strict_json(text):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, 'duplicate JSON key: '+key)
            result[key] = value
        return result
    def number(value):
        result = float(value)
        require(math.isfinite(result), 'nonfinite JSON number')
        return result
    return json.loads(text, object_pairs_hook=pairs, parse_float=number,
        parse_constant=lambda value: require(False, 'nonfinite JSON constant'))

def read(path):
    return strict_json(Path(path).read_text())

def completed_phase_gate(phase):
    require(type(phase.get('schema')) is int and phase['schema'] == 1, 'unexpected phase schema')
    require(phase.get('status') == 'default_build_passed_not_port_accepted' and phase.get('phase') == 'conagua', 'phase did not pass')
    require(phase.get('worker_sha256') == WORKER_SHA and phase.get('full_port_complete') is False and
            phase.get('proof_acceptance') is False and 'error' not in phase, 'phase source/acceptance boundary')
    require(type(phase.get('warning_review_required')) is bool, 'warning flag must be a primitive boolean')

def check_policy(policy):
    require(policy == POLICY, 'resource profile differs')
    for name in ('rss_cap_bytes', 'reserve_bytes'):
        require(type(policy[name]) is int, 'noninteger policy bytes')
    for name in ('timeout_seconds', 'sampling_seconds'):
        require(type(policy[name]) in (int, float) and math.isfinite(policy[name]), 'invalid policy numeric field')

def verify_anchored_command(evidence, receipt_path, receipt_sha, receipt):
    require(receipt_path.name == 'receipt.json', 'canonical receipt required')
    entry = evidence.command_record('native_conagua_default', receipt_path.parent, receipt)
    require(entry['receipt_sha256'] == receipt_sha, 'helper receipt is not the selected anchor')
    verified = evidence.verify_command(entry, RUNNER_SHA)
    require(verified == receipt and sha(receipt_path) == receipt_sha, 'helper verified a different receipt')
    request = read(receipt_path.parent/'request.json')
    require(request['policy'] == receipt['policy'], 'anchored policy differs from raw request')
    check_policy(request['policy'])

def check_sample_history(samples, admission, elapsed):
    require(isinstance(samples, list) and bool(samples), 'empty resource sample history')
    require(type(elapsed) in (int, float) and math.isfinite(elapsed) and 0 <= elapsed <= 43200, 'invalid elapsed time')
    previous = 0
    for sample in samples:
        current = sample['elapsed_seconds']
        require(type(current) in (int, float) and math.isfinite(current) and previous <= current <= elapsed,
                'sample time is unordered or exceeds completed elapsed time')
        check_oom_frame(admission, sample['memory'])
        previous = current

def package_manifest_gate(project, kraken, profile):
    wanted = {'version': '1.3.0', 'packagesDir': '.lake/packages', 'packages': [{
        'url': profile['origin'], 'type': 'git', 'subDir': None, 'scope': '', 'rev': profile['commit'],
        'name': 'Kraken', 'manifestFile': 'lake-manifest.json', 'inputRev': profile['commit'],
        'inherited': False, 'configFile': 'lakefile.toml'}], 'name': 'ConAgua', 'lakeDir': '.lake', 'fixedToolchain': False}
    require(project == wanted and project['packages'][0]['inherited'] is False and project['fixedToolchain'] is False,
            'exact Kraken package manifest differs')
    require(kraken == {'version': '1.1.0', 'packagesDir': '.lake/packages', 'packages': [],
                      'name': 'Kraken', 'lakeDir': '.lake'}, 'Kraken transitive manifest differs')

def target_contract_gate(expected, targets):
    require(targets == TARGETS, 'con-agua default target set differs')
    require(len(expected['modules']) == len(set(expected['modules'])) == 1721 and
            len(expected['required_files']) == len(set(expected['required_files'])) == 6884,
            'default target expansion differs')
    require(expected['modules'] == sorted(expected['modules']) and expected['required_files'] == sorted(
        ['lib/lean/'+name.replace('.', '/')+suffix for name in expected['modules']
         for suffix in ('.olean', '.ilean', '.trace')] +
        ['ir/'+name.replace('.', '/')+'.c' for name in expected['modules']]), 'default artifact facets differ')

def command_argv(python, project, name, targets):
    require(targets == TARGETS, 'con-agua default target set differs')
    flags = {'build': ['--no-cache', '--rehash', '--verbose'], 'freshness': ['--no-cache', '--no-build', '--rehash']}
    require(name in flags, 'unrecognized phase command')
    return [str(python), '-I', '-B', str(project/'scripts/lake'), *flags[name], 'build', *targets]

def cache_layout_gate(artifacts, cache_names, stage_exists):
    require(set(artifacts['files']) == {'project', 'Kraken', 'warning_log_store'}, 'artifact owner set differs')
    require(set(cache_names) <= {'logs'} and not stage_exists, 'cold cache contains mappings/artifacts/staging')
    require(all(re.fullmatch(r'logs/ConAgua/[0-9a-f]{16}\.json', name)
                for name in artifacts['files']['warning_log_store']), 'unexpected warning-store path')

def warning_store_gate(relative, row, trace):
    require(type(row) is dict and set(row) == {'module', 'log'} and type(row['module']) is str and
            type(row['log']) is list, 'malformed warning-store record')
    module = row['module']
    require(module.endswith('.lean') and '..' not in Path(module).parts and not Path(module).is_absolute() and
            (module == 'ConAgua.lean' or module.split('/')[0] in ('ConAgua', 'ConAguaAsm')), 'invalid warning-store module')
    require(relative == 'logs/ConAgua/'+trace['depHash']+'.json' and trace['synthetic'] is False and
            row['log'] == [entry for entry in trace['log'] if entry.get('level') != 'trace'], 'warning-store trace linkage differs')
    return classified_warnings([{**entry, 'package': 'warning_log_store', 'module': module}
                                for entry in row['log'] if entry.get('level') in ('warning', 'error')])

def verify_warning_store(project, artifacts):
    result = []
    for relative in artifacts['files']['warning_log_store']:
        row = read(project/'_tmp/lake-cache-v2'/relative)
        require(type(row) is dict and type(row.get('module')) is str, 'malformed warning-store module')
        module = row['module']
        require(module.endswith('.lean') and '..' not in Path(module).parts and not Path(module).is_absolute(), 'unsafe warning-store module')
        trace_name = 'lib/lean/'+module[:-5]+'.trace'
        require(trace_name in artifacts['files']['project'], 'warning-store trace missing')
        result += warning_store_gate(relative, row, read(project/'.lake/build'/trace_name))
    return result

def resource_history_gate(receipt, admission, final, samples):
    admitted_headroom, cgroup_paths, host_total = check_memory(admission)
    check_memory(final, cgroup_paths, host_total)
    require(admitted_headroom >= 23*1024**3, 'insufficient admission headroom')
    nonnegative_int(receipt['sampled_peak_group_rss_bytes'], 'receipt RSS')
    nonnegative_int(receipt['minimum_headroom_bytes'], 'receipt minimum headroom')
    require(type(receipt['elapsed_seconds']) in (int, float) and math.isfinite(receipt['elapsed_seconds']) and
            0 <= receipt['elapsed_seconds'] <= 43200, 'invalid elapsed time')
    check_sample_history(samples, admission, receipt['elapsed_seconds'])
    for name in ('pid', 'ppid', 'pgrp', 'start_ticks'):
        nonnegative_int(receipt['leader'][name], 'leader ' + name)
    require(receipt['leader']['pid'] > 0 and receipt['leader']['pgrp'] == receipt['leader']['pid'], 'invalid leader group')
    for sample in samples:
        check_memory(sample['memory'], cgroup_paths, host_total)
        require(type(sample['elapsed_seconds']) in (int, float) and math.isfinite(sample['elapsed_seconds']) and
                0 <= sample['elapsed_seconds'] <= 43200, 'invalid sample time')
        require(isinstance(sample['members'], list), 'invalid process members')
        identities = set()
        for member in sample['members']:
            for name in ('pid', 'ppid', 'pgrp', 'start_ticks', 'rss_bytes'):
                nonnegative_int(member[name], 'member ' + name)
            require(member['pid'] > 0 and (member['pid'], member['start_ticks']) not in identities, 'duplicate/invalid process identity')
            identities.add((member['pid'], member['start_ticks']))
    require(receipt['sampled_peak_group_rss_bytes'] == max([0]+[sum(p['rss_bytes'] for p in s['members']) for s in samples]), 'RSS summary differs')
    require(receipt['minimum_headroom_bytes'] == min([admission['effective_headroom_bytes']]+[s['memory']['effective_headroom_bytes'] for s in samples]), 'headroom summary differs')
    require(receipt['elapsed_seconds'] <= 43200, 'timeout exceeded')
    for sample in samples:
        require(sum(p['rss_bytes'] for p in sample['members']) <= 16*1024**3, 'sample RSS exceeded')
        require(sample['memory']['effective_headroom_bytes'] >= 7*1024**3, 'sample reserve violated')
        require(all(p['pgrp'] == receipt['leader']['pid'] for p in sample['members']), 'foreign process group')
        require(sample['elapsed_seconds'] <= 43200, 'sample timeout exceeded')
    check_oom_frame(admission, final)


def audit(receipt_path, receipt_sha):
    # No phase/build/library read occurs before this finalized outer anchor.
    code_guard()
    anchor(receipt_sha)
    receipt_path = canonical_receipt_path(receipt_path, EVIDENCE_ROOT)
    require(sha(receipt_path) == receipt_sha, 'final runner receipt digest differs')
    receipt = read(receipt_path)
    completed_receipt_gate(receipt)
    plan_path = CLOUD / 'native-core-build-plan-v1.json'
    require(sha(plan_path) == PLAN_SHA, 'reviewed build plan changed')
    plan = read(plan_path)
    phase_plan = next(row for row in plan['phases'] if row['phase'] == 'conagua')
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
    reviewed_phase = next(row for row in read(source_review_path)['phases'] if row['phase'] == 'conagua')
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
                              'reserve_gib': 7.0, 'rss_gib': 16.0, 'timeout_seconds': 43200.0}, 'worker parent guard differs')
    proof = Path(child[child.index('--proof-root')+1])
    project = proof / 'native-builds/v1/con-agua'
    native = proof / 'native-tools'
    profile = worker.PROFILES['conagua']
    prefix = native / 'lean' / profile['directory']
    source_path = CLOUD / 'evidence/native-staging-v1/con-agua-source-inventory.json'
    tool_evidence = CLOUD / 'evidence/native-toolchain-v1' / worker.INSTALL_DIRECTORY
    source = worker.load_json_bytes(source_path, profile['source_sha'])
    installation = worker.load_json_bytes(tool_evidence/'receipt.json', worker.INSTALL_RECEIPT_SHA)
    tools = worker.load_json_bytes(tool_evidence/'conagua-inventory.json.gz', profile['tool_inventory_sha'], compressed=True)
    kraken_path = CLOUD / 'evidence/native-staging-v1/kraken-source-inventory.json'
    kraken = worker.load_json_bytes(kraken_path, worker.KRAKEN['source_sha'])
    kraken_project = project / '.lake/packages/Kraken'
    source_now = {'project': worker.verify_source(project, source, profile),
                  'Kraken': worker.verify_source(kraken_project, kraken, worker.KRAKEN, False)}
    require(phase['source_before'] == phase['source_after'] == source_now, 'source bytes/revision/metadata changed')
    require((project/'lean-toolchain').read_text().strip() == profile['toolchain'], 'toolchain selector changed')
    package_manifest_gate(read(project/'lake-manifest.json'), read(kraken_project/'lake-manifest.json'), worker.KRAKEN)
    expected = worker.expected_targets(tomllib.loads((project/'lakefile.toml').read_text()), source, profile['targets'])
    target_contract_gate(expected, profile['targets'])
    require(phase['expected_targets'] == profile['targets'] and phase['expected_artifacts'] == expected, 'recorded target contract differs')
    distribution_now = worker.verify_distribution(native, 'conagua', profile, tools, installation)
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
    for command, name in zip(phase['commands'], ['build', 'freshness']):
        require(command['argv'] == command_argv(child[0], project, name, profile['targets']), 'default/freshness argv differs')
        child_exit_gate(command)
        require(command['cwd'] == str(project) and command['log'] == name+'.log', 'command result differs')
        require(sha(output/command['log']) == command['log_sha256'], 'command log changed')
        for line_number, line in enumerate((output/command['log']).read_text().splitlines(), 1):
            if re.search(r'(?:^|\s)(?:warning|error):', line, re.I):
                log_warnings.append({'log': command['log'], 'line': line_number, 'text': line})
            require(not ('declaration uses' in line.lower() and 'sorry' in line.lower()), 'admission warning in actual log')
    # Rehash every artifact and enforce authentic fresh trace/default facets.
    current = worker.inspect_outputs(project, expected, 'conagua')
    require(current == artifacts and not current['missing_expected_files'], 'output inventory/traces changed or incomplete')
    cache_layout_gate(current, [p.name for p in (project/'_tmp/lake-cache-v2').iterdir()]
                      if (project/'_tmp/lake-cache-v2').exists() else [], worker.safe_path(project/'_tmp/lake-stage').exists())
    store_warnings = verify_warning_store(project, current)
    require(phase['warning_review_required'] == bool(current['warnings_and_errors']), 'warning flag differs')
    warnings = classified_warnings(current['warnings_and_errors']) + store_warnings
    require(not any(r['classification'] != 'warning_requires_human_scope_review' for r in warnings), 'error/admitted declaration detected')

    attempt = receipt_path.parent
    admission, final = read(attempt/'admission.json'), read(attempt/'final-memory.json')
    samples = [strict_json(line) for line in (attempt/'samples.jsonl').read_text().splitlines()]
    resource_history_gate(receipt, admission, final, samples)
    # A completed receipt can remain unchanged while files mutate later; rebind
    # final receipts/logs after the long artifact/distribution reads as well.
    require(sha(receipt_path) == receipt_sha and sha(phase_path) == receipt['outputs'][str(phase_path)] and
            sha(artifact_path) == receipt['outputs'][str(artifact_path)], 'final evidence changed during review')
    for command in phase['commands']:
        require(sha(output/command['log']) == command['log_sha256'], 'log changed during review')
    for path,digest in {plan_path: PLAN_SHA, worker_path: WORKER_SHA, CLOUD/'linux_job.py': RUNNER_SHA,
                        CLOUD/'hol_evidence.py': EVIDENCE_SHA, source_review_path: SOURCE_REVIEW_SHA}.items():
        require(sha(path) == digest, 'reviewed control changed during audit')
    # Resource/request bytes read after the first receipt check must still be
    # exactly those hashed by that selected, finalized runner receipt.
    require(canonical_receipt_path(receipt_path, EVIDENCE_ROOT) == receipt_path, 'final receipt path changed')
    verify_anchored_command(evidence, receipt_path, receipt_sha, receipt)
    code_guard()
    return {
        'schema': 'native_conagua_completed_phase_audit_v1',
        'status': 'completed_build_integrity_verified_warning_review_pending' if warnings or log_warnings else 'completed_build_integrity_verified_no_warnings',
        'scope': 'Pinned upstream con-agua and Kraken default build integrity only; no fixtures/native semantic correspondence/full port claim',
        'receipt': str(receipt_path), 'receipt_sha256': receipt_sha, 'phase_sha256': sha(phase_path),
        'artifacts_sha256': sha(artifact_path), 'worker_sha256': WORKER_SHA, 'runner_sha256': RUNNER_SHA,
        'plan_sha256': PLAN_SHA, 'source_review_sha256': SOURCE_REVIEW_SHA, 'review_script_sha256': sha(__file__), 'common_auditor_sha256': COMMON_SHA,
        'exact_default_targets': profile['targets'], 'explicit_module_roots': len(expected['modules']),
        'required_artifacts': len(expected['required_files']),
        'all_artifact_files_rehashed': {name: len(files) for name,files in current['files'].items()},
        'source_before_after_and_current_exact': source_now,
        'selected_tool_before_after_and_current_exact': distribution_now,
        'fresh_traces_and_no_build_rehash_command_checked': True,
        'kraken_sources_manifest_and_outputs_checked': True, 'cold_cache_layout_checked': True,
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
