#!/usr/bin/env python3
"""Read-only verification of actual static32 source/receipt/export/state evidence."""
import argparse
import json
import math
from pathlib import Path

import hol_evidence
import linux_job
import rebuild_hol_static32 as static

DRIVER_SHA = '14a6cdb9e1c90d07eb51cb0bcb5389f8152d3ac2b803772d0cf155b8ae290445'
PREDECESSOR_REVIEW_SHA = '1324fe0a439fe7f7ac47b3869ddd65bc65de74ec8f34108d028535ba23d2b4a5'
PLAN_SHA = '1652bf0ad4339cef0a97b359fa3cd08ecd61eaeaee4ea802d71c995fa7c67e3f'


def check_boundary(result, core, prefix, foundation, checker, base32, base64, relational11, table21, checked_parts56, prior, scopes):
    required = {
        'status': 'fresh_static32_exact137_exports_and_state_extension_passed',
        'baseline_project_units_replayed_if_passed': 242,
        'fresh_mathematical_compiler_opens': scopes,
        'core_build': str(core), 'foundation_build': str(foundation), 'checker5_build': str(checker),
        'base32_build': str(base32), 'base64_build': str(base64), 'relational11_build': str(relational11), 'table21_build': str(table21), 'checked_parts56_build': str(checked_parts56), 'checked_parts4_build': str(prior), 'prefix': str(prefix),
        'checked_parts4_result_sha256': static.CHECKED_PARTS4_RESULT_SHA,
        'checked_parts4_ledger_sha256': static.CHECKED_PARTS4_LEDGER_SHA,
        'checked_parts4_actual_review_sha256': static.PREDECESSOR_ACTUAL_REVIEW_SHA,
        'checked_parts4_runtime_receipt_sha256': static.PREDECESSOR_RUNTIME_RECEIPT_SHA,
        'expected_export_ledger_sha256': static.LEDGER_SHA,
        'scope': '32 selected static mathematical units after exact prefix210; not registry446 or stage2'}
    for key, expected in required.items():
        if result.get(key) != expected:
            raise ValueError('invalid static32 acceptance boundary: ' + key)
    for key in ('full_port_complete', 'port_proof_acceptance', 'historical_registry_identity_claimed',
                'historical_mathematical_compile_argv_recovered', 'historical_ordered_compiler_opens_recovered'):
        if result.get(key) is not False:
            raise ValueError('invalid static32 false boundary: ' + key)
    if 'exception' in result:
        raise ValueError('static32 result records an exception')


def check_policy(receipt, seconds):
    policy = receipt['policy']
    for key, expected in (('timeout_seconds', seconds), ('rss_cap_bytes', 1024 ** 3),
                          ('reserve_bytes', 7 * 1024 ** 3), ('sampling_seconds', 0.1)):
        if policy.get(key) != expected:
            raise ValueError('static32 command resource policy differs: ' + key)
    if (receipt['sampled_peak_group_rss_bytes'] > policy['rss_cap_bytes'] or
            receipt['minimum_headroom_bytes'] < policy['reserve_bytes']):
        raise ValueError('static32 command exceeded sampled resource policy')


def natural(value, name, positive=False):
    if type(value) is not int or value < (1 if positive else 0):
        raise ValueError('invalid nonnegative resource integer: ' + name)
    return value


def finite_seconds(value):
    if type(value) not in (int, float) or not math.isfinite(value) or value < 0:
        raise ValueError('invalid resource elapsed seconds')
    return value


def memory_headroom(memory, baseline=None):
    """Recompute the runner's visible-cgroup limit, without reclaim assumptions."""
    total = natural(memory['host_total_bytes'], 'host total', positive=True)
    available = natural(memory['host_available_bytes'], 'host available')
    if available > total or memory['scope'] != 'visible cgroup v2 ancestors; host ancestors outside namespace are unobservable':
        raise ValueError('invalid memory observation scope or host availability')
    groups = memory['cgroups']
    if not groups or not isinstance(groups, list):
        raise ValueError('missing visible cgroup ancestry')
    paths = [row['path'] for row in groups]
    if (any(not isinstance(path, str) or not Path(path).is_absolute() for path in paths) or
            len(set(paths)) != len(paths)):
        raise ValueError('invalid or duplicate visible cgroup ancestry')
    if baseline is not None and paths != [row['path'] for row in baseline['cgroups']]:
        raise ValueError('visible cgroup ancestry changed')
    headroom = available
    for index, group in enumerate(groups):
        usage = natural(group['usage_bytes'], 'cgroup usage')
        limits = group['limits_bytes']
        if set(limits) != {'memory.max', 'memory.high'}:
            raise ValueError('missing cgroup memory limit')
        for limit in limits.values():
            if limit is not None:
                headroom = min(headroom, max(0, natural(limit, 'cgroup limit') - usage))
        for value in group['events'].values():
            natural(value, 'cgroup event')
        for counter in ('oom', 'oom_kill'):
            value = natural(group['events'][counter], counter)
            if baseline is not None and value != baseline['cgroups'][index]['events'][counter]:
                raise ValueError('cgroup OOM counter changed')
    if natural(memory['effective_headroom_bytes'], 'effective headroom') != headroom:
        raise ValueError('recorded effective headroom differs from raw memory observations')
    return headroom


def process_identity(member):
    for key in ('pid', 'pgrp', 'start_ticks'):
        natural(member[key], key, positive=True)
    for key in ('ppid', 'rss_bytes'):
        natural(member[key], key)
    if not isinstance(member['state'], str) or len(member['state']) != 1:
        raise ValueError('invalid sampled process state')
    return member['pid'], member['start_ticks']


def verify_resource_evidence(attempt, receipt):
    """Check already hash-verified observations, not an unsampled peak claim.

    The final snapshot is checked for OOM/ancestry and arithmetic, but the
    runner's minimum includes admission and live samples only. Whole receipt
    time includes final hashing, so only recorded live times use the job cap.
    """
    for key in ('full_port_complete', 'proof_acceptance'):
        if receipt.get(key) is not False:
            raise ValueError('command receipt falsely claims proof acceptance')
    if receipt.get('scope') != 'command execution evidence only':
        raise ValueError('unexpected command acceptance scope')
    admission = json.loads((attempt / 'admission.json').read_text())
    final = json.loads((attempt / 'final-memory.json').read_text())
    minimum = memory_headroom(admission)
    cap, reserve = receipt['policy']['rss_cap_bytes'], receipt['policy']['reserve_bytes']
    if minimum < cap + reserve:
        raise ValueError('command admitted without required headroom')
    leader = receipt['leader']
    leader_identity = process_identity(leader)
    if leader['pgrp'] != leader['pid']:
        raise ValueError('invalid command process-group leader')
    elapsed = finite_seconds(receipt['elapsed_seconds'])
    peak, previous_time, count = 0, 0, 0
    with (attempt / 'samples.jsonl').open() as stream:
        for line in stream:
            sample = json.loads(line)
            time = finite_seconds(sample['elapsed_seconds'])
            if time < previous_time or time > receipt['policy']['timeout_seconds'] or time > elapsed:
                raise ValueError('sampled elapsed time out of order or outside command cap')
            previous_time = time
            headroom = memory_headroom(sample['memory'], admission)
            minimum = min(minimum, headroom)
            members = sample['members']
            if not isinstance(members, list):
                raise ValueError('invalid sampled process-group members')
            identities = [process_identity(member) for member in members]
            if len({pid for pid, _ in identities}) != len(identities):
                raise ValueError('duplicate sampled process')
            for member, identity in zip(members, identities):
                if member['pgrp'] != leader['pid'] or (member['pid'] == leader['pid'] and identity != leader_identity):
                    raise ValueError('sampled process escaped group or leader identity changed')
            rss = sum(member['rss_bytes'] for member in members)
            if headroom < reserve or rss > cap:
                raise ValueError('raw observation exceeds live resource policy')
            peak = max(peak, rss)
            count += 1
    memory_headroom(final, admission)
    if (natural(receipt['sampled_peak_group_rss_bytes'], 'peak RSS') != peak or
            natural(receipt['minimum_headroom_bytes'], 'minimum headroom') != minimum):
        raise ValueError('resource summary differs from raw observations')
    return count


def verify_step(entry, expected, build, growing, checked_files):
    if (entry['label'] != expected['label'] or entry['command'] != expected['command'] or
            entry['cwd'] != str(build) or set(entry['outputs']) != set(expected['outputs'])):
        raise ValueError('static32 command does not implement exact reviewed recipe')
    receipt = hol_evidence.verify_command(entry, linux_job.sha(linux_job.__file__), checked_files)
    if receipt['inputs'] != growing:
        raise ValueError('static32 source/library/prior-object provenance incomplete')
    check_policy(receipt, expected['seconds'])
    verify_resource_evidence(Path(entry['attempt']), receipt)
    return receipt


def verify_static32_result(core, prefix, foundation, checker, base32, base64, relational11, table21, checked_parts56, prior, build):
    core, prefix, foundation, checker, base32, base64, relational11, table21, checked_parts56, prior, build = [
        path.resolve(strict=True) for path in (core, prefix, foundation, checker, base32, base64, relational11, table21, checked_parts56, prior, build)]
    for path, expected in ((Path(static.__file__), DRIVER_SHA),
                           (Path(static.four_review.__file__), PREDECESSOR_REVIEW_SHA),
                           (Path(__file__).parent / 'static32-linux-plan-v1.json', PLAN_SHA)):
        if linux_job.sha(path) != expected:
            raise ValueError('changed reviewed static32 driver or predecessor validator')
    result = json.loads((build / 'static32-result.json').read_text())
    cloud = Path(__file__).parent
    prior_contract, units, sources, expected, provenance, scopes = static.source_contract(cloud)
    check_boundary(result, core, prefix, foundation, checker, base32, base64, relational11, table21, checked_parts56, prior, scopes)
    previous, previous_ledger, _ = static.verify_predecessor(core, prefix, foundation, checker, base32, base64, relational11, table21, checked_parts56, prior)
    core_result = json.loads((core / 'bootstrap-result.json').read_text())
    for name, source in sources.items():
        if linux_job.sha(source) != linux_job.sha(build / name):
            raise ValueError('staged static32 source differs: ' + name)
    base = dict(previous['inputs'])
    for path in [Path(static.__file__), Path(static.four_review.__file__),
                 prior / 'checked_parts4-result.json', prior / 'checked_parts4-ledger.json', static.predecessor_review_path(),
                 *provenance, *sources.values(), *[build / n for n in sources]]:
        base[str(path.resolve())] = linux_job.sha(path)
    initial = json.loads((build / 'inputs.json').read_text())
    if initial['inputs'] != base or initial['commands'] != [] or initial['status'] != 'not_passed':
        raise ValueError('static32 initial source/input inventory differs')
    for key, value in initial.items():
        if key not in ('status', 'inputs', 'commands') and result.get(key) != value:
            raise ValueError('static32 initial/final boundary differs: ' + key)
    commands = static.static32_recipe(prefix, core, foundation, checker, base32, base64, relational11, table21, checked_parts56, prior,
        build, core_result, prior_contract, units, scopes)
    if len(commands) != 38 or len(commands) != len(result['commands']):
        raise ValueError('incomplete static32 command chain')
    growing = dict(base)
    checked_files = {}
    receipts = []
    for entry, expected_command in zip(result['commands'], commands):
        receipt = verify_step(entry, expected_command, build, growing, checked_files)
        growing.update(receipt['outputs'])
        receipts.append(receipt)
    if result['inputs'] != growing:
        raise ValueError('static32 final source/object provenance differs')
    hol_evidence.verify_input_chain(receipts, result['inputs'])
    if (result['replay_attempt'] != result['commands'][-1]['attempt'] or
            result['objinfo_attempt'] != result['commands'][-2]['attempt']):
        raise ValueError('static32 runtime/metadata receipt linkage differs')
    ledger = static.audit_log((Path(result['replay_attempt']) / 'command.log').read_text(), expected, previous_ledger)
    if ledger['embedded_checked_parts4'] != previous_ledger:
        raise ValueError('same-process checked_parts4 differs from accepted predecessor')
    if (linux_job.sha(build / 'static32-ledger.json') != result['ledger_sha256'] or
            json.loads((build / 'static32-ledger.json').read_text()) != ledger):
        raise ValueError('static32 recorded ledger differs from actual kernel log')
    return result, ledger, receipts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('core-build', 'prefix', 'foundation-build', 'checker5-build', 'base32-build', 'base64-build',
                 'relational11-build', 'table21-build', 'checked-parts56-build', 'checked-parts4-build', 'static32-build', 'report'):
        parser.add_argument('--' + name, type=Path, required=True)
    args = parser.parse_args()
    if args.report.exists():
        raise FileExistsError('use a fresh review path')
    result, ledger, receipts = verify_static32_result(args.core_build, args.prefix, args.foundation_build,
        args.checker5_build, args.base32_build, args.base64_build, args.relational11_build, args.table21_build, args.checked_parts56_build, args.checked_parts4_build, args.static32_build)
    report = {
        'status': 'actual_static32_exact137_exports_and_full_receipt_chain_verified',
        'static32_result': str(args.static32_build / 'static32-result.json'),
        'static32_result_sha256': linux_job.sha(args.static32_build / 'static32-result.json'),
        'static32_ledger_sha256': result['ledger_sha256'], 'review_script_sha256': linux_job.sha(__file__),
        'command_count': len(receipts), 'export_count': len(ledger['exports']),
        'state_term_counts': {kind: len(rows) for kind, rows in ledger['terms'].items()},
        'new_definitions_observed': ledger['new_definitions_observed'],
        'registry_counts': {kind: len(rows) for kind, rows in ledger['state'].items()},
        'same_process_checked_parts4_and_all_prior_ledgers_exactly_preserved': True,
        'source_object_executable_receipt_chain_verified': True,
        'raw_resource_observations_recomputed': True,
        'resource_scope': 'Visible cgroup ancestry and recorded process-group samples only; no unsampled peak or allocation reservation claim.',
        'all_receipt_hashes': [entry['receipt_sha256'] for entry in result['commands']],
        'maximum_sampled_group_rss_bytes': max(row['sampled_peak_group_rss_bytes'] for row in receipts),
        'minimum_effective_headroom_bytes': min(row['minimum_headroom_bytes'] for row in receipts),
        'runtime_elapsed_seconds': receipts[-1]['elapsed_seconds'],
        'historical_mathematical_compile_argv_recovered': False,
        'historical_ordered_compiler_opens_recovered': False,
        'full_port_complete': False, 'port_proof_acceptance': False,
        'scope': 'Actual static32 after exact prefix210; fresh mathematical prefix242 only. Compiler namespaces reconstructed; no historical argv/registry446 identity or stage2 claim.'}
    with args.report.open('x') as stream:
        json.dump(report, stream, indent=2)
        stream.write('\n')
    print(json.dumps({key: report[key] for key in ('status', 'command_count', 'export_count',
        'state_term_counts', 'new_definitions_observed', 'runtime_elapsed_seconds')}))


if __name__ == '__main__':
    main()
