"""Run a single serial HOL segment with parallel SHA-256 input sweeps.

The control flow matches replay_hol_knot.execute and
check_hol_knot_replay.{check_commands,reconstruct}. See source comparison
tests. The original serial runner is required for all prior commands.
"""
import hashlib
import json
from pathlib import Path
import shutil
import time
import traceback

from check_hol_stage3_delta import source_bindings
import hol_evidence
import linux_job_parallel as supervisor
from linux_job_parallel import GIB, exclusive_json, run, sha
import replay_hol_knot as knot
from replay_hol_knot import PINS, REVIEW
import replay_hol_stage2 as s2
from replay_hol_stage2 import CLOUD, check_search, checked_bytes, linked_units, require

RUNNER_SHA = '660522709059b1d6f20ecad7053bcee098923a872f2defff7e86ff02af1b5586'


def supervisor_files():
    path = CLOUD / 'linux_job_parallel.py'
    require(Path(supervisor.__file__).resolve() == path and sha(path) == RUNNER_SHA,
            'different hashing supervisor')
    return {path: RUNNER_SHA, CLOUD / 'linux_job.py': s2.RUNNER_SHA,
            Path(__file__).resolve(): sha(__file__)}


def execute(build, prepared, audit, origin):
    """Run one fully staged segment and preserve the receipt chain, even on failure."""
    (plan, jobs, files, inputs, aliases, search, linked, loaded, units,
     prior_log, prefix) = prepared
    require(prior_log is not None and build == build.resolve() and not build.exists(),
            'missing predecessor or reused build directory')
    build.mkdir(parents=True)
    result = {'status': 'incomplete', 'full_port_complete': False, 'proof_acceptance': False,
              'stage3_review_sha256': PINS[REVIEW], 'commands': [], 'inputs': inputs,
              'scope': 'Mathematical replay of dynamic promise knot prerequisites.',
              'first': plan['first'], 'last': plan['last'], **origin}
    try:
        exclusive_json(build / 'knot-plan.json', plan)
        inputs[str(build / 'knot-plan.json')] = sha(build / 'knot-plan.json')
        for directory in ('runtime-home', 'runtime-tmp'):
            (build / directory).mkdir()
        for name, data in files.items():
            with (build / name).open('xb') as out:
                out.write(data)
            inputs[str(build / name)] = hashlib.sha256(data).hexdigest()
        deadline = time.monotonic() + 7200
        for index, row in enumerate(jobs, 1):
            s2.check_search(search, aliases, inputs)
            require(shutil.disk_usage(build).free >= 8 * GIB, 'insufficient disk headroom')
            require(time.monotonic() + row['seconds'] <= deadline, 'generation deadline')
            attempt, receipt = run(row['command'], build, build / 'evidence', list(inputs),
                                   row['outputs'], row['seconds'], GIB, 7 * GIB)
            result['commands'].append(hol_evidence.command_record(row['label'], attempt, receipt))
            print(index, row['label'], receipt['status'], attempt, flush=True)
            require(receipt['status'] == 'command_passed_not_proof_accepted', f'failed: {attempt}')
            require(receipt['inputs'] == inputs, 'changed knot command input')
            inputs.update(receipt['outputs'])
            if row['label'] == 'ocamlobjinfo':
                require(s2.linked_units((attempt / 'command.log').read_text()) == linked,
                        'linked registry differs from predecessor')
        s2.check_search(search, aliases, inputs)
        cache = {}
        receipts = [hol_evidence.verify_command(entry, RUNNER_SHA, cache) for entry in result['commands']]
        hol_evidence.verify_input_chain(receipts, inputs)
        report = audit(attempt / 'command.log', prior_log, linked, loaded, units, prefix, plan)
        exclusive_json(build / 'knot-audit.json', report)
        result.update(status='knot_mathematical_replay_passed_pending_review', baseline_units=linked,
                      audit_sha256=sha(build / 'knot-audit.json'), loaded_units=loaded + units)
        print('Checked the selected knot extension. Review pending.')
    except BaseException:
        result['exception'] = traceback.format_exc()
        raise
    finally:
        exclusive_json(build / 'knot-result.json', result)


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
