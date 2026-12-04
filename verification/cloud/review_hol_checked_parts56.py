#!/usr/bin/env python3
"""Read-only verification of actual checked_parts56 source/receipt/export/state evidence."""
import argparse
import json
from pathlib import Path

import hol_evidence
import linux_job
import rebuild_hol_checked_parts56 as checked

DRIVER_SHA = 'f820516d86111a7c1853d471b65bb5f182b5890b474549c34981bd48bc79f056'
PREDECESSOR_REVIEW_SHA = '20652971975d623aded70309ac2b53a603ae318bd3ecab6f95263ddf512f16f0'


def check_boundary(result, core, prefix, foundation, checker, base32, base64, relational11, prior, scopes):
    required = {
        'status': 'fresh_checked_parts56_exact250_exports_and_state_extension_passed',
        'baseline_project_units_replayed_if_passed': 206,
        'fresh_mathematical_compiler_opens': scopes,
        'core_build': str(core), 'foundation_build': str(foundation), 'checker5_build': str(checker),
        'base32_build': str(base32), 'base64_build': str(base64), 'relational11_build': str(relational11), 'table21_build': str(prior), 'prefix': str(prefix),
        'table21_result_sha256': checked.TABLE21_RESULT_SHA,
        'table21_ledger_sha256': checked.TABLE21_LEDGER_SHA,
        'expected_export_ledger_sha256': checked.LEDGER_SHA,
        'scope': '56 selected checked-parts mathematical units after exact prefix150; not registry446 or stage2'}
    for key, expected in required.items():
        if result.get(key) != expected:
            raise ValueError('invalid checked_parts56 acceptance boundary: ' + key)
    for key in ('full_port_complete', 'port_proof_acceptance', 'historical_registry_identity_claimed',
                'historical_mathematical_compile_argv_recovered'):
        if result.get(key) is not False:
            raise ValueError('invalid checked_parts56 false boundary: ' + key)
    if 'exception' in result:
        raise ValueError('checked_parts56 result records an exception')


def check_policy(receipt, seconds):
    policy = receipt['policy']
    for key, expected in (('timeout_seconds', seconds), ('rss_cap_bytes', 1024 ** 3),
                          ('reserve_bytes', 7 * 1024 ** 3), ('sampling_seconds', 0.1)):
        if policy.get(key) != expected:
            raise ValueError('checked_parts56 command resource policy differs: ' + key)
    if (receipt['sampled_peak_group_rss_bytes'] > policy['rss_cap_bytes'] or
            receipt['minimum_headroom_bytes'] < policy['reserve_bytes']):
        raise ValueError('checked_parts56 command exceeded sampled resource policy')


def verify_checked_parts56_result(core, prefix, foundation, checker, base32, base64, relational11, prior, build):
    core, prefix, foundation, checker, base32, base64, relational11, prior, build = [
        path.resolve(strict=True) for path in (core, prefix, foundation, checker, base32, base64, relational11, prior, build)]
    for path, expected in ((Path(checked.__file__), DRIVER_SHA),
                           (Path(checked.table_review.__file__), PREDECESSOR_REVIEW_SHA)):
        if linux_job.sha(path) != expected:
            raise ValueError('changed reviewed checked_parts56 driver or predecessor validator')
    result = json.loads((build / 'checked_parts56-result.json').read_text())
    cloud = Path(__file__).parent
    catalog, rel_units, prior_units, prior_scopes, units, sources, expected, provenance, scopes = checked.source_contract(cloud)
    check_boundary(result, core, prefix, foundation, checker, base32, base64, relational11, prior, scopes)
    previous, previous_ledger, _ = checked.verify_predecessor(core, prefix, foundation, checker, base32, base64, relational11, prior)
    core_result = json.loads((core / 'bootstrap-result.json').read_text())
    for name, source in sources.items():
        if linux_job.sha(source) != linux_job.sha(build / name):
            raise ValueError('staged checked_parts56 source differs: ' + name)
    base = dict(previous['inputs'])
    for path in [Path(checked.__file__), Path(checked.table_review.__file__),
                 prior / 'table21-result.json', prior / 'table21-ledger.json',
                 *provenance, *sources.values(), *[build / n for n in sources]]:
        base[str(path.resolve())] = linux_job.sha(path)
    initial = json.loads((build / 'inputs.json').read_text())
    if initial['inputs'] != base or initial['commands'] != [] or initial['status'] != 'not_passed':
        raise ValueError('checked_parts56 initial source/input inventory differs')
    for key, value in initial.items():
        if key not in ('status', 'inputs', 'commands') and result.get(key) != value:
            raise ValueError('checked_parts56 initial/final boundary differs: ' + key)
    commands = checked.checked_parts56_recipe(prefix, core, foundation, checker, base32, base64, relational11, prior,
        build, core_result, catalog, rel_units, prior_units, prior_scopes, units, scopes)
    if len(commands) != len(result['commands']):
        raise ValueError('incomplete checked_parts56 command chain')
    growing = dict(base)
    checked_files = {}
    receipts = []
    for entry, expected_command in zip(result['commands'], commands):
        if (entry['label'] != expected_command['label'] or entry['command'] != expected_command['command'] or
                entry['cwd'] != str(build) or set(entry['outputs']) != set(expected_command['outputs'])):
            raise ValueError('checked_parts56 command does not implement exact reviewed recipe')
        receipt = hol_evidence.verify_command(entry, linux_job.sha(linux_job.__file__), checked_files)
        if receipt['inputs'] != growing:
            raise ValueError('checked_parts56 source/library/prior-object provenance incomplete')
        check_policy(receipt, expected_command['seconds'])
        growing.update(receipt['outputs'])
        receipts.append(receipt)
    if result['inputs'] != growing:
        raise ValueError('checked_parts56 final source/object provenance differs')
    hol_evidence.verify_input_chain(receipts, result['inputs'])
    if (result['replay_attempt'] != result['commands'][-1]['attempt'] or
            result['objinfo_attempt'] != result['commands'][-2]['attempt']):
        raise ValueError('checked_parts56 runtime/metadata receipt linkage differs')
    ledger = checked.audit_log((Path(result['replay_attempt']) / 'command.log').read_text(), expected, previous_ledger)
    if ledger['embedded_table21'] != previous_ledger:
        raise ValueError('same-process table21 differs from accepted predecessor')
    if (linux_job.sha(build / 'checked_parts56-ledger.json') != result['ledger_sha256'] or
            json.loads((build / 'checked_parts56-ledger.json').read_text()) != ledger):
        raise ValueError('checked_parts56 recorded ledger differs from actual kernel log')
    return result, ledger, receipts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('core-build', 'prefix', 'foundation-build', 'checker5-build', 'base32-build', 'base64-build',
                 'relational11-build', 'table21-build', 'checked-parts56-build', 'report'):
        parser.add_argument('--' + name, type=Path, required=True)
    args = parser.parse_args()
    if args.report.exists():
        raise FileExistsError('use a fresh review path')
    result, ledger, receipts = verify_checked_parts56_result(args.core_build, args.prefix, args.foundation_build,
        args.checker5_build, args.base32_build, args.base64_build, args.relational11_build, args.table21_build, args.checked_parts56_build)
    report = {
        'status': 'actual_checked_parts56_exact250_exports_and_full_receipt_chain_verified',
        'checked_parts56_result': str(args.checked_parts56_build / 'checked_parts56-result.json'),
        'checked_parts56_result_sha256': linux_job.sha(args.checked_parts56_build / 'checked_parts56-result.json'),
        'checked_parts56_ledger_sha256': result['ledger_sha256'], 'review_script_sha256': linux_job.sha(__file__),
        'command_count': len(receipts), 'export_count': len(ledger['exports']),
        'state_term_counts': {kind: len(rows) for kind, rows in ledger['terms'].items()},
        'new_definitions_observed': ledger['new_definitions_observed'],
        'registry_counts': {kind: len(rows) for kind, rows in ledger['state'].items()},
        'same_process_table21_and_all_prior_ledgers_exactly_preserved': True,
        'source_object_executable_receipt_chain_verified': True,
        'all_receipt_hashes': [entry['receipt_sha256'] for entry in result['commands']],
        'maximum_sampled_group_rss_bytes': max(row['sampled_peak_group_rss_bytes'] for row in receipts),
        'minimum_effective_headroom_bytes': min(row['minimum_headroom_bytes'] for row in receipts),
        'runtime_elapsed_seconds': receipts[-1]['elapsed_seconds'],
        'historical_mathematical_compile_argv_recovered': False,
        'full_port_complete': False, 'port_proof_acceptance': False,
        'scope': 'Actual checked_parts56 after exact prefix150; fresh mathematical prefix206 only, not historical446 registry identity or stage2.'}
    with args.report.open('x') as stream:
        json.dump(report, stream, indent=2)
        stream.write('\n')
    print(json.dumps({key: report[key] for key in ('status', 'command_count', 'export_count',
        'state_term_counts', 'new_definitions_observed', 'runtime_elapsed_seconds')}))


if __name__ == '__main__':
    main()
