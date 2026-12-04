#!/usr/bin/env python3
"""Read-only verification of actual checked_parts4 source/receipt/export/state evidence."""
import argparse
import json
from pathlib import Path

import hol_evidence
import linux_job
import rebuild_hol_checked_parts4_v2 as four

DRIVER_SHA = 'a4a862274e549beca3668b574b68f229b0678e306f64e00c49b3cafb7fbffcd0'
PREDECESSOR_REVIEW_SHA = '3f28eaab71b2da9de0885cbedf8ef7ed6145dc6efc83b576875d2a83255377d7'


def check_boundary(result, core, prefix, foundation, checker, base32, base64, relational11, table21, prior, scopes):
    required = {
        'status': 'fresh_checked_parts4_exact9_exports_and_state_extension_passed',
        'baseline_project_units_replayed_if_passed': 210,
        'fresh_mathematical_compiler_opens': scopes,
        'core_build': str(core), 'foundation_build': str(foundation), 'checker5_build': str(checker),
        'base32_build': str(base32), 'base64_build': str(base64), 'relational11_build': str(relational11), 'table21_build': str(table21), 'checked_parts56_build': str(prior), 'prefix': str(prefix),
        'checked_parts56_result_sha256': four.CHECKED_PARTS56_RESULT_SHA,
        'checked_parts56_ledger_sha256': four.CHECKED_PARTS56_LEDGER_SHA,
        'checked_parts56_actual_review_sha256': four.PREDECESSOR_ACTUAL_REVIEW_SHA,
        'checked_parts56_runtime_receipt_sha256': four.PREDECESSOR_RUNTIME_RECEIPT_SHA,
        'expected_export_ledger_sha256': four.LEDGER_SHA,
        'scope': '4 selected checked-parts mathematical units after exact prefix206; not registry446 or stage2'}
    for key, expected in required.items():
        if result.get(key) != expected:
            raise ValueError('invalid checked_parts4 acceptance boundary: ' + key)
    for key in ('full_port_complete', 'port_proof_acceptance', 'historical_registry_identity_claimed',
                'historical_mathematical_compile_argv_recovered'):
        if result.get(key) is not False:
            raise ValueError('invalid checked_parts4 false boundary: ' + key)
    if result.get('historical_ordered_compiler_opens_recovered') is not True:
        raise ValueError('invalid checked_parts4 recovered compiler-open boundary')
    if 'exception' in result:
        raise ValueError('checked_parts4 result records an exception')


def check_policy(receipt, seconds):
    policy = receipt['policy']
    for key, expected in (('timeout_seconds', seconds), ('rss_cap_bytes', 1024 ** 3),
                          ('reserve_bytes', 7 * 1024 ** 3), ('sampling_seconds', 0.1)):
        if policy.get(key) != expected:
            raise ValueError('checked_parts4 command resource policy differs: ' + key)
    if (receipt['sampled_peak_group_rss_bytes'] > policy['rss_cap_bytes'] or
            receipt['minimum_headroom_bytes'] < policy['reserve_bytes']):
        raise ValueError('checked_parts4 command exceeded sampled resource policy')


def verify_checked_parts4_result(core, prefix, foundation, checker, base32, base64, relational11, table21, prior, build):
    core, prefix, foundation, checker, base32, base64, relational11, table21, prior, build = [
        path.resolve(strict=True) for path in (core, prefix, foundation, checker, base32, base64, relational11, table21, prior, build)]
    for path, expected in ((Path(four.__file__), DRIVER_SHA),
                           (Path(four.checked_review.__file__), PREDECESSOR_REVIEW_SHA)):
        if linux_job.sha(path) != expected:
            raise ValueError('changed reviewed checked_parts4 driver or predecessor validator')
    result = json.loads((build / 'checked_parts4-result.json').read_text())
    cloud = Path(__file__).parent
    prior_contract, units, sources, expected, provenance, scopes = four.source_contract(cloud)
    check_boundary(result, core, prefix, foundation, checker, base32, base64, relational11, table21, prior, scopes)
    previous, previous_ledger, _ = four.verify_predecessor(core, prefix, foundation, checker, base32, base64, relational11, table21, prior)
    core_result = json.loads((core / 'bootstrap-result.json').read_text())
    for name, source in sources.items():
        if linux_job.sha(source) != linux_job.sha(build / name):
            raise ValueError('staged checked_parts4 source differs: ' + name)
    base = dict(previous['inputs'])
    for path in [Path(four.__file__), Path(four.checked_review.__file__),
                 prior / 'checked_parts56-result.json', prior / 'checked_parts56-ledger.json', four.predecessor_review_path(),
                 *provenance, *sources.values(), *[build / n for n in sources]]:
        base[str(path.resolve())] = linux_job.sha(path)
    initial = json.loads((build / 'inputs.json').read_text())
    if initial['inputs'] != base or initial['commands'] != [] or initial['status'] != 'not_passed':
        raise ValueError('checked_parts4 initial source/input inventory differs')
    for key, value in initial.items():
        if key not in ('status', 'inputs', 'commands') and result.get(key) != value:
            raise ValueError('checked_parts4 initial/final boundary differs: ' + key)
    commands = four.checked_parts4_recipe(prefix, core, foundation, checker, base32, base64, relational11, table21, prior,
        build, core_result, prior_contract, units, scopes)
    if len(commands) != len(result['commands']):
        raise ValueError('incomplete checked_parts4 command chain')
    growing = dict(base)
    checked_files = {}
    receipts = []
    for entry, expected_command in zip(result['commands'], commands):
        if (entry['label'] != expected_command['label'] or entry['command'] != expected_command['command'] or
                entry['cwd'] != str(build) or set(entry['outputs']) != set(expected_command['outputs'])):
            raise ValueError('checked_parts4 command does not implement exact reviewed recipe')
        receipt = hol_evidence.verify_command(entry, linux_job.sha(linux_job.__file__), checked_files)
        if receipt['inputs'] != growing:
            raise ValueError('checked_parts4 source/library/prior-object provenance incomplete')
        check_policy(receipt, expected_command['seconds'])
        growing.update(receipt['outputs'])
        receipts.append(receipt)
    if result['inputs'] != growing:
        raise ValueError('checked_parts4 final source/object provenance differs')
    hol_evidence.verify_input_chain(receipts, result['inputs'])
    if (result['replay_attempt'] != result['commands'][-1]['attempt'] or
            result['objinfo_attempt'] != result['commands'][-2]['attempt']):
        raise ValueError('checked_parts4 runtime/metadata receipt linkage differs')
    ledger = four.audit_log((Path(result['replay_attempt']) / 'command.log').read_text(), expected, previous_ledger)
    if ledger['embedded_checked_parts56'] != previous_ledger:
        raise ValueError('same-process checked_parts56 differs from accepted predecessor')
    if (linux_job.sha(build / 'checked_parts4-ledger.json') != result['ledger_sha256'] or
            json.loads((build / 'checked_parts4-ledger.json').read_text()) != ledger):
        raise ValueError('checked_parts4 recorded ledger differs from actual kernel log')
    return result, ledger, receipts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('core-build', 'prefix', 'foundation-build', 'checker5-build', 'base32-build', 'base64-build',
                 'relational11-build', 'table21-build', 'checked-parts56-build', 'checked-parts4-build', 'report'):
        parser.add_argument('--' + name, type=Path, required=True)
    args = parser.parse_args()
    if args.report.exists():
        raise FileExistsError('use a fresh review path')
    result, ledger, receipts = verify_checked_parts4_result(args.core_build, args.prefix, args.foundation_build,
        args.checker5_build, args.base32_build, args.base64_build, args.relational11_build, args.table21_build, args.checked_parts56_build, args.checked_parts4_build)
    report = {
        'status': 'actual_checked_parts4_exact9_exports_and_full_receipt_chain_verified',
        'checked_parts4_result': str(args.checked_parts4_build / 'checked_parts4-result.json'),
        'checked_parts4_result_sha256': linux_job.sha(args.checked_parts4_build / 'checked_parts4-result.json'),
        'checked_parts4_ledger_sha256': result['ledger_sha256'], 'review_script_sha256': linux_job.sha(__file__),
        'command_count': len(receipts), 'export_count': len(ledger['exports']),
        'state_term_counts': {kind: len(rows) for kind, rows in ledger['terms'].items()},
        'new_definitions_observed': ledger['new_definitions_observed'],
        'registry_counts': {kind: len(rows) for kind, rows in ledger['state'].items()},
        'same_process_checked_parts56_and_all_prior_ledgers_exactly_preserved': True,
        'source_object_executable_receipt_chain_verified': True,
        'all_receipt_hashes': [entry['receipt_sha256'] for entry in result['commands']],
        'maximum_sampled_group_rss_bytes': max(row['sampled_peak_group_rss_bytes'] for row in receipts),
        'minimum_effective_headroom_bytes': min(row['minimum_headroom_bytes'] for row in receipts),
        'runtime_elapsed_seconds': receipts[-1]['elapsed_seconds'],
        'historical_mathematical_compile_argv_recovered': False,
        'historical_ordered_compiler_opens_recovered': True,
        'full_port_complete': False, 'port_proof_acceptance': False,
        'scope': 'Actual checked_parts4 after exact prefix206; fresh mathematical prefix210 only, not historical446 registry identity or stage2.'}
    with args.report.open('x') as stream:
        json.dump(report, stream, indent=2)
        stream.write('\n')
    print(json.dumps({key: report[key] for key in ('status', 'command_count', 'export_count',
        'state_term_counts', 'new_definitions_observed', 'runtime_elapsed_seconds')}))


if __name__ == '__main__':
    main()
