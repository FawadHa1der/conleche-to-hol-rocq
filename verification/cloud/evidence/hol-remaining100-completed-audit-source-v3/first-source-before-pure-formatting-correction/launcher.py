"""Unexecuted proposal: root outer collection for the V3 audit recipe with a field-specific timestamp correction.

Only the frozen exact-buffer loader may enter main. The child linux_job and
guard retain all artifact, resource, process, lock and admission checks.
"""
import argparse
import base64
import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
HERE = CLOUD / 'evidence/hol-remaining100-completed-audit-outer-source-v2'
SELF = HERE / 'launcher.py'
RECIPE = {'path': str(CLOUD / 'hol-remaining100-completed-audit-launch-recipe-v3.json'),
          'sha256': '890036aa5900a9192f64544cc86aed50705de77dad4fd040d87449d054192d5e'}
GUARD_REVIEW_PATH = str(CLOUD / 'hol-remaining100-completed-audit-root-source-review-v3.json')
OUT = CLOUD / 'evidence/hol-remaining100-completed-audit-outer-v3'


def require(value, message):
    if not value:
        raise ValueError(message)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False)


def strict_json(data):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, 'duplicate JSON key')
            result[key] = value
        return result
    def constant(value):
        raise ValueError('nonfinite JSON constant ' + value)
    return json.loads(data, object_pairs_hook=pairs, parse_constant=constant)


def now():
    return datetime.datetime.now(datetime.timezone.utc)


def parse_process_identity(raw, pid):
    fields = raw[raw.rfind(')') + 2:].split()
    require(raw.startswith(str(pid) + ' (') and len(fields) >= 20, 'invalid process stat')
    values = [int(fields[index]) for index in (1, 2, 3, 19)]
    require(all(value > 0 for value in values), 'invalid process identity integers')
    return {'pid': pid, 'parent_pid': values[0], 'process_group': values[1],
            'session': values[2], 'start_ticks': values[3], 'raw_proc_stat': raw}


def process_identity(pid):
    return parse_process_identity(Path('/proc/' + str(pid) + '/stat').read_text(), pid)


def checked_json(ref):
    require(type(ref) is dict and set(ref) == {'path', 'sha256'}, 'closed descriptor')
    return strict_json(_READ_CHECKED(ref['path'], ref['sha256']))


def validate_outer_review(review, refs):
    require(set(review) == {'schema', 'issuer', 'recorded_utc', 'source_review_passed',
            'blocking_findings', 'checked_files', 'independent_source_review',
            'execution_authorization', 'proof_acceptance', 'full_port_complete'}, 'outer review keys')
    require(review['schema'] == 'hol_remaining100_completed_audit_outer_root_source_review_v2'
            and review['issuer'] == 'root' and review['source_review_passed'] is True
            and review['blocking_findings'] == [], 'root outer source clearance')
    for key in ('execution_authorization', 'proof_acceptance', 'full_port_complete'):
        require(review[key] is False, 'source clearance cannot grant ' + key)
    require(type(review['checked_files']) is dict, 'source review pin map')
    for ref in refs:
        require(review['checked_files'].get(ref['path']) == ref['sha256'], 'source omitted from review')
    peer = review['independent_source_review']
    require(type(peer) is dict and set(peer) == {'path', 'sha256'}
            and review['checked_files'].get(peer['path']) == peer['sha256'], 'peer review not pinned')


def validate_guard_review(ref, review, recipe):
    require(type(ref) is dict and set(ref) == {'path', 'sha256'}
            and ref['path'] == GUARD_REVIEW_PATH, 'wrong late-bound guard review descriptor')
    require(type(ref['sha256']) is str and len(ref['sha256']) == 64
            and all(c in '0123456789abcdef' for c in ref['sha256']), 'guard review SHA256 required')
    require(review['schema'] == 'hol_remaining100_completed_audit_root_source_review_v3'
            and review['source_review_passed'] is True and review['blocking_findings'] == [],
            'guard source review differs')
    for key in ('execution_authorization', 'proof_acceptance', 'full_port_complete'):
        require(review[key] is False, 'guard source review cannot grant ' + key)
    for pin in (RECIPE, recipe['guard']):
        require(review['checked_files'].get(pin['path']) == pin['sha256'], 'guard review source pin omitted')
    for path, digest in recipe['pure_helper_pins'].items():
        require(review['checked_files'].get(path) == digest, 'guard review helper pin omitted')


def validate_activation(activation, concrete, recipe, instant):
    require(set(activation) == set('schema issuer one_shot serial_slot_assigned '
            'all_jobs_since_recovery_listed issued_utc recipe guard root_source_review '
            'recovery_certificate baseline_activation producer_plan fresh_absence resource_policy '
            'report proof_acceptance full_port_complete'.split()), 'activation keys')
    require(activation['schema'] == 'hol_remaining100_completed_audit_root_activation_v3'
            and activation['issuer'] == 'root', 'root audit activation')
    for key in ('one_shot', 'serial_slot_assigned', 'all_jobs_since_recovery_listed'):
        require(activation[key] is True, 'activation assertion ' + key)
    require(activation['proof_acceptance'] is False and activation['full_port_complete'] is False,
            'activation is not proof acceptance')
    require(activation['recipe'] == RECIPE and activation['guard'] == recipe['guard']
            and activation['root_source_review'] == concrete['bindings']['root_source_review']
            and activation['root_source_review']['path'] == GUARD_REVIEW_PATH
            and activation['recovery_certificate'] == concrete['bindings']['root_recovery_certificate']
            and canonical(activation['resource_policy']) == canonical(recipe['resource_policy'])
            and activation['report'] == recipe['report'], 'activation binding differs')
    issued = datetime.datetime.fromisoformat(activation['issued_utc'])
    require(issued.utcoffset() == datetime.timedelta(0), 'activation must use UTC')
    require(0 <= (instant - issued).total_seconds() <= 120, 'activation is stale or future')


def write_exclusive(path, data):
    with open(path, 'xb') as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())


def save(name, value):
    write_exclusive(OUT / name, (canonical(value) + '\n').encode('utf-8'))


def make_outcome(started, finished, launcher_pid, runner_pid, runner_code, error,
                 concrete_ref, review_ref, activation_ref, transcript_exists, raw):
    return {'schema': 'hol_remaining100_completed_audit_outer_outcome_v1',
            'status': 'runner_zero_exit_pending_root_verification' if error is None and runner_code == 0
                      else 'outer_or_runner_failure_pending_root_review',
            'started_utc': started, 'finished_utc': finished, 'launcher_pid': launcher_pid,
            'runner_pid': runner_pid, 'runner_exit_code': runner_code,
            'outer_exit_code': 0 if error is None and runner_code == 0 else 1,
            'concrete': concrete_ref, 'outer_source_review': review_ref, 'activation': activation_ref,
            'error': error, 'runner_combined_output': {'path': str(OUT / 'runner-combined-output.bin'),
                 'exists': transcript_exists, 'byte_count': len(raw),
                 'sha256': hashlib.sha256(raw).hexdigest(), 'encoding': 'base64',
                 'data': base64.b64encode(raw).decode('ascii')},
            'direct_tool_terminal_collected': False, 'root_terminal_verification': None,
            'proof_acceptance': False, 'full_port_complete': False}


def main():
    started = now().isoformat()
    parser = argparse.ArgumentParser()
    parser.add_argument('--concrete', required=True)
    parser.add_argument('--concrete-sha256', required=True)
    parser.add_argument('--outer-source-review', required=True)
    parser.add_argument('--outer-source-review-sha256', required=True)
    args = parser.parse_args()
    require(globals().get('_OUTER_CHECKED_REF', {}).get('path') == str(SELF)
            and callable(globals().get('_READ_CHECKED')), 'exact-buffer root loader required')
    concrete_ref = {'path': args.concrete, 'sha256': args.concrete_sha256}
    review_ref = {'path': args.outer_source_review, 'sha256': args.outer_source_review_sha256}
    recipe = checked_json(RECIPE)
    binder_ref = recipe['template_binder']
    binder_bytes = _READ_CHECKED(binder_ref['path'], binder_ref['sha256'])
    concrete = checked_json(concrete_ref)
    guard_review_ref = concrete['bindings']['root_source_review']
    require(type(guard_review_ref) is dict and set(guard_review_ref) == {'path', 'sha256'}
            and guard_review_ref['path'] == GUARD_REVIEW_PATH, 'wrong guard review path')
    review = checked_json(review_ref)
    validate_outer_review(review, [_OUTER_CHECKED_REF, RECIPE, binder_ref, recipe['guard'],
                                  recipe['runner'], guard_review_ref])
    guard_review = checked_json(guard_review_ref)
    validate_guard_review(guard_review_ref, guard_review, recipe)
    namespace = {'__name__': '_root_retained_pure_binder', '__file__': binder_ref['path']}
    exec(compile(binder_bytes, binder_ref['path'], 'exec', dont_inherit=True, optimize=0), namespace)
    expected = namespace['instantiate'](recipe, concrete['bindings'])
    require(canonical(concrete) == canonical(expected), 'concrete is not exact binder output')
    require(concrete['expected_input_sha256'].get(RECIPE['path']) == RECIPE['sha256'], 'recipe input pin differs')
    activation_ref = concrete['bindings']['root_activation']
    activation = checked_json(activation_ref)
    require(recipe['outer_evidence_directory'] == str(OUT), 'outer directory differs')
    # These source checks do not dereference any original artifact or receipt.
    for ref in (recipe['guard'], recipe['runner']):
        _READ_CHECKED(ref['path'], ref['sha256'])
    require(OUT.parent.resolve(strict=True) == OUT.parent, 'noncanonical outer parent')
    for path in (OUT, Path(recipe['audit_directory']), Path(recipe['job_evidence'])):
        require(not os.path.lexists(path), 'output generation already exists: ' + str(path))
    # Only after source/concrete validation may this wrapper claim its output directory.
    OUT.mkdir(mode=0o700)
    runner = None
    runner_code = None
    error = None
    transcript = OUT / 'runner-combined-output.bin'
    try:
        launcher_identity = process_identity(os.getpid())
        launch = {'schema': 'hol_remaining100_completed_audit_outer_launch_start_v1',
                  'started_utc': started, 'recorded_utc': now().isoformat(),
                  'launcher_pid': os.getpid(), 'launcher_process_identity': launcher_identity,
                  'concrete': concrete_ref, 'outer_source_review': review_ref,
                  'launcher_source': _OUTER_CHECKED_REF, 'activation': activation_ref,
                  'command_argv': concrete['command_argv'], 'cwd': str(ROOT),
                  'proof_acceptance': False, 'full_port_complete': False}
        save('launch-start.json', launch)
        with open(transcript, 'xb') as output:
            # Freshness is rechecked after all preparation, immediately before dispatch.
            validate_activation(activation, concrete, recipe, now())
            dispatch_started = now().isoformat()
            runner = subprocess.Popen(concrete['command_argv'], cwd=ROOT,
                                      stdout=output, stderr=subprocess.STDOUT)
            popen_returned = now().isoformat()
            runner_identity = process_identity(runner.pid)
            require(runner_identity['parent_pid'] == os.getpid(), 'runner parent identity differs')
            save('runner-start.json', {'schema': 'hol_remaining100_completed_audit_runner_start_v1',
                 'dispatch_started_utc': dispatch_started, 'popen_returned_utc': popen_returned,
                 'recorded_utc': now().isoformat(),
                 'launcher_pid': os.getpid(), 'runner_pid': runner.pid,
                 'runner_process_identity': runner_identity, 'concrete': concrete_ref,
                 'proof_acceptance': False, 'full_port_complete': False})
            runner_code = runner.wait()
            output.flush()
            os.fsync(output.fileno())
    except BaseException as exc:
        error = {'type': type(exc).__name__, 'message': str(exc)}
        if runner is not None:
            # Do not manufacture a terminal status or kill a child on record-write failure.
            runner_code = runner.wait()
    raw = transcript.read_bytes() if transcript.exists() else b''
    outcome = make_outcome(started, now().isoformat(), os.getpid(),
                           None if runner is None else runner.pid, runner_code, error,
                           concrete_ref, review_ref, activation_ref, transcript.exists(), raw)
    save('outer-outcome.json', outcome)
    # Exactly one JSON envelope, including every combined-output byte; no truncation.
    print(canonical(outcome), flush=True)
    return outcome['outer_exit_code']


if __name__ == '__main__':
    raise SystemExit(main())
