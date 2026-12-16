#!/usr/bin/env python3
"""Reconstruct a completed HOL knot replay from its inputs and raw logs, read-only."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True

from check_hol_stage3_delta import source_bindings
import hol_evidence
from linux_job import GIB, sha
import replay_hol_knot as knot
from replay_hol_stage2 import RUNNER_SHA, check_search, checked_bytes, linked_units, require


def check_commands(build, jobs, entries, inputs):
    """Bind each receipt to the regenerated request and cumulative file map."""
    cache, logs = {}, []
    for job, entry in zip(jobs, entries, strict=True):
        attempt = Path(entry['attempt'])
        require(attempt.parent == build / 'evidence' and attempt.resolve() == attempt
                and entry['label'] == job['label'] and entry['cwd'] == str(build)
                and entry['command'] == job['command'], 'wrong command ' + job['label'])
        receipt = hol_evidence.verify_command(entry, RUNNER_SHA, cache)
        require(receipt['inputs'] == inputs and receipt['expected_outputs'] == job['outputs'],
                'wrong inputs or outputs for ' + job['label'])
        policy = receipt['policy']
        admission = json.loads((attempt / 'admission.json').read_bytes())
        require(policy['timeout_seconds'] == job['seconds'] and policy['sampling_seconds'] == 0.1
                and policy['rss_cap_bytes'] == GIB and policy['reserve_bytes'] == 7 * GIB
                and admission['effective_headroom_bytes'] >= 8 * GIB
                and receipt['sampled_peak_group_rss_bytes'] <= GIB
                and receipt['minimum_headroom_bytes'] >= 7 * GIB,
                'unexpected resource policy or measurement for ' + job['label'])
        inputs.update(receipt['outputs'])
        logs.append(attempt / 'command.log')
    return logs


def check(build, last=110):
    require(65 <= last <= 110, 'outside reviewed registration range')
    return reconstruct(build, 65, last, knot.prepare, knot.audit_run, {})


def reconstruct(build, first, last, prepare, audit_run, origin):
    """Rebuild one replay segment from its exact source and predecessor."""
    result_path = build / 'knot-result.json'
    require(result_path.is_file(), 'missing knot result in ' + str(build))
    result = json.loads(result_path.read_bytes())
    require(result['status'] == 'knot_mathematical_replay_passed_pending_review'
            and result['first'] == first and result['last'] == last
            and all(result[key] == value for key, value in origin.items())
            and result['stage3_review_sha256'] == knot.PINS[knot.REVIEW]
            and result['proof_acceptance'] is False and result['full_port_complete'] is False,
            'incomplete or unexpected knot replay')
    (plan, jobs, files, inputs, aliases, search, linked, loaded, units,
     prior_log, prefix) = prepare(build, last)
    files['knot-plan.json'] = (json.dumps(plan, indent=2, sort_keys=True) + '\n').encode()
    for name, data in files.items():
        path = build / name
        require(not path.is_symlink() and path.read_bytes() == data, 'wrong staged file ' + name)
        inputs[str(path)] = hashlib.sha256(data).hexdigest()
    source_bindings(build, plan)
    logs = check_commands(build, jobs, result['commands'], inputs)
    require(inputs == result['inputs'], 'wrong final file map')
    check_search(search, aliases, inputs)
    require(linked_units(logs[-2].read_text()) == linked == result['baseline_units']
            and loaded + units == result['loaded_units'], 'wrong OCaml registry')
    audit = audit_run(logs[-1], prior_log, linked, loaded, units, prefix, plan)
    require(audit == json.loads(checked_bytes(build / 'knot-audit.json', result['audit_sha256'])),
            'raw replay log does not reproduce the recorded audit')
    delta = audit['registrations']
    return {
        'first': first, 'last': last, **origin, 'sources': len(plan['ordered_sources']),
        'commands': len(logs), 'registered_units': len(linked + loaded + units),
        'exports': len(audit['exports']), 'declarations': len(audit['declarations']),
        'type_witnesses': len(audit['witnesses']), 'renamings': len(audit['renamings']),
        'new_types': delta['new_types'], 'new_constants': delta['new_constants'],
        'new_definitions': delta['new_definitions'], 'audit_reproduced': True,
        'result_sha256': sha(result_path), 'runtime_log_sha256': sha(logs[-1]),
        'audit_sha256': result['audit_sha256'], 'plan_sha256': inputs[str(build / 'knot-plan.json')],
        'proof_acceptance': False, 'full_port_complete': False,
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', type=Path, required=True)
    parser.add_argument('--last', type=int, default=110)
    args = parser.parse_args()
    sys.setrecursionlimit(10000)
    print(json.dumps(check(args.build.resolve(strict=True), args.last), indent=2))
