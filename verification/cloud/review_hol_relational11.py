#!/usr/bin/env python3
"""Read-only verification of actual relational11 source/receipt/export/state evidence."""
import argparse
import json
from pathlib import Path

import hol_evidence
import linux_job
import rebuild_hol_relational11 as relational

DRIVER_SHA = '85a1de974e88ac337a31e9e4852aac24c1243c7c3cf867e8c8c0468f51be9c9d'
PREDECESSOR_REVIEW_SHA = '8518967a96afbc2a0fc71d8c4de66056b8e0cc89c3879db2babe4958ed3328a8'


def check_boundary(result, core, prefix, foundation, checker, base32, prior):
    required = {
        'status': 'fresh_relational11_exact22_exports_and_state_extension_passed',
        'baseline_project_units_replayed_if_passed': 129,
        'fresh_mathematical_compiler_opens': ['Hol_loader', 'Hol_fast'],
        'core_build': str(core), 'foundation_build': str(foundation), 'checker5_build': str(checker),
        'base32_build': str(base32), 'base64_build': str(prior), 'prefix': str(prefix),
        'base64_result_sha256': relational.BASE64_RESULT_SHA,
        'base64_ledger_sha256': relational.BASE64_LEDGER_SHA,
        'expected_export_ledger_sha256': relational.LEDGER_SHA,
        'scope': '11 selected relational mathematical units after exact prefix118; not registry446 or stage2'}
    for key, expected in required.items():
        if result.get(key) != expected:
            raise ValueError('invalid relational11 acceptance boundary: ' + key)
    for key in ('full_port_complete', 'port_proof_acceptance', 'historical_registry_identity_claimed',
                'historical_mathematical_compile_argv_recovered'):
        if result.get(key) is not False:
            raise ValueError('invalid relational11 false boundary: ' + key)
    if 'exception' in result:
        raise ValueError('relational11 result records an exception')


def check_policy(receipt, seconds):
    policy = receipt['policy']
    for key, expected in (('timeout_seconds', seconds), ('rss_cap_bytes', 1024 ** 3),
                          ('reserve_bytes', 7 * 1024 ** 3), ('sampling_seconds', 0.1)):
        if policy.get(key) != expected:
            raise ValueError('relational11 command resource policy differs: ' + key)
    if (receipt['sampled_peak_group_rss_bytes'] > policy['rss_cap_bytes'] or
            receipt['minimum_headroom_bytes'] < policy['reserve_bytes']):
        raise ValueError('relational11 command exceeded sampled resource policy')


def verify_relational11_result(core, prefix, foundation, checker, base32, prior, build):
    core, prefix, foundation, checker, base32, prior, build = [
        path.resolve(strict=True) for path in (core, prefix, foundation, checker, base32, prior, build)]
    for path, expected in ((Path(relational.__file__), DRIVER_SHA),
                           (Path(relational.base64_review.__file__), PREDECESSOR_REVIEW_SHA)):
        if linux_job.sha(path) != expected:
            raise ValueError('changed reviewed relational11 driver or predecessor validator')
    result = json.loads((build / 'relational11-result.json').read_text())
    check_boundary(result, core, prefix, foundation, checker, base32, prior)
    previous, previous_ledger, _ = relational.verify_predecessor(core, prefix, foundation, checker, base32, prior)
    core_result = json.loads((core / 'bootstrap-result.json').read_text())
    cloud = Path(__file__).parent
    catalog, units, sources, expected, provenance = relational.source_contract(cloud)
    for name, source in sources.items():
        if linux_job.sha(source) != linux_job.sha(build / name):
            raise ValueError('staged relational11 source differs: ' + name)
    base = dict(previous['inputs'])
    for path in [Path(relational.__file__), Path(relational.base64_review.__file__),
                 prior / 'base64-result.json', prior / 'base64-ledger.json',
                 *provenance, *sources.values(), *[build / n for n in sources]]:
        base[str(path.resolve())] = linux_job.sha(path)
    initial = json.loads((build / 'inputs.json').read_text())
    if initial['inputs'] != base or initial['commands'] != [] or initial['status'] != 'not_passed':
        raise ValueError('relational11 initial source/input inventory differs')
    for key, value in initial.items():
        if key not in ('status', 'inputs', 'commands') and result.get(key) != value:
            raise ValueError('relational11 initial/final boundary differs: ' + key)
    commands = relational.relational11_recipe(prefix, core, foundation, checker, base32, prior,
                                              build, core_result, catalog, units)
    if len(commands) != len(result['commands']):
        raise ValueError('incomplete relational11 command chain')
    growing = dict(base)
    checked = {}
    receipts = []
    for entry, expected_command in zip(result['commands'], commands):
        if (entry['label'] != expected_command['label'] or entry['command'] != expected_command['command'] or
                entry['cwd'] != str(build) or set(entry['outputs']) != set(expected_command['outputs'])):
            raise ValueError('relational11 command does not implement exact reviewed recipe')
        receipt = hol_evidence.verify_command(entry, linux_job.sha(linux_job.__file__), checked)
        if receipt['inputs'] != growing:
            raise ValueError('relational11 source/library/prior-object provenance incomplete')
        check_policy(receipt, expected_command['seconds'])
        growing.update(receipt['outputs'])
        receipts.append(receipt)
    if result['inputs'] != growing:
        raise ValueError('relational11 final source/object provenance differs')
    hol_evidence.verify_input_chain(receipts, result['inputs'])
    if (result['replay_attempt'] != result['commands'][-1]['attempt'] or
            result['objinfo_attempt'] != result['commands'][-2]['attempt']):
        raise ValueError('relational11 runtime/metadata receipt linkage differs')
    prior_base32 = previous_ledger['embedded_base32']
    ledger = relational.audit_log((Path(result['replay_attempt']) / 'command.log').read_text(), expected,
        previous_ledger['exports'], prior_base32['exports'], prior_base32['embedded_checker5']['exports'],
        prior_base32['embedded_checker5']['embedded_foundation']['exports'])
    if ledger['embedded_base64'] != previous_ledger:
        raise ValueError('same-process base64 differs from accepted predecessor')
    if (linux_job.sha(build / 'relational11-ledger.json') != result['ledger_sha256'] or
            json.loads((build / 'relational11-ledger.json').read_text()) != ledger):
        raise ValueError('relational11 recorded ledger differs from actual kernel log')
    return result, ledger, receipts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('core-build', 'prefix', 'foundation-build', 'checker5-build', 'base32-build',
                 'base64-build', 'relational11-build', 'report'):
        parser.add_argument('--' + name, type=Path, required=True)
    args = parser.parse_args()
    if args.report.exists():
        raise FileExistsError('use a fresh review path')
    result, ledger, receipts = verify_relational11_result(args.core_build, args.prefix, args.foundation_build,
        args.checker5_build, args.base32_build, args.base64_build, args.relational11_build)
    report = {
        'status': 'actual_relational11_exact22_exports_and_full_receipt_chain_verified',
        'relational11_result': str(args.relational11_build / 'relational11-result.json'),
        'relational11_result_sha256': linux_job.sha(args.relational11_build / 'relational11-result.json'),
        'relational11_ledger_sha256': result['ledger_sha256'], 'review_script_sha256': linux_job.sha(__file__),
        'command_count': len(receipts), 'export_count': len(ledger['exports']),
        'state_term_counts': {kind: len(rows) for kind, rows in ledger['terms'].items()},
        'new_definitions_observed': ledger['new_definitions_observed'],
        'registry_counts': {kind: len(rows) for kind, rows in ledger['state'].items()},
        'same_process_base64_and_all_prior_ledgers_exactly_preserved': True,
        'source_object_executable_receipt_chain_verified': True,
        'all_receipt_hashes': [entry['receipt_sha256'] for entry in result['commands']],
        'maximum_sampled_group_rss_bytes': max(row['sampled_peak_group_rss_bytes'] for row in receipts),
        'minimum_effective_headroom_bytes': min(row['minimum_headroom_bytes'] for row in receipts),
        'runtime_elapsed_seconds': receipts[-1]['elapsed_seconds'],
        'historical_mathematical_compile_argv_recovered': False,
        'full_port_complete': False, 'port_proof_acceptance': False,
        'scope': 'Actual relational11 after exact prefix118; fresh mathematical prefix129 only, not historical446 registry identity or stage2.'}
    with args.report.open('x') as stream:
        json.dump(report, stream, indent=2)
        stream.write('\n')
    print(json.dumps({key: report[key] for key in ('status', 'command_count', 'export_count',
        'state_term_counts', 'new_definitions_observed', 'runtime_elapsed_seconds')}))


if __name__ == '__main__':
    main()
