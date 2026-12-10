"""Root-only finite recovery issuance; no auditor, compiler or archive job."""
import ast
import copy
import datetime
import hashlib
import json
import math
import os
from pathlib import Path
import re
import stat
import sys

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
E = C / 'evidence'
OUT = E / 'hol-remaining100-reconnect-v2'
ISSUE = OUT / 'root-issuance-v1'
CERT = OUT / 'root-recovered-session.json'
GUARD = E / 'guard-hol-remaining100-completed-audit-v3.py'
GUARD_SHA = '78662532b88691c4624dbd4f79e421cf3078fb819d2d102100dd5e5a4738d902'
PREP = E / 'prepare-hol-completed-audit-root-v4.py'
PREP_SHA = '235348cee54bffb1592450097ebe2b42937d2d5bbd1fc6f51a1358639c7124ef'
PREP_REVIEW = C / 'hol-completed-audit-root-preparer-root-source-review-v4.json'
ASSEMBLER = E / 'hol-remaining100-reconnect-source-v2/assemble-certificate.py'
ASSEMBLER_SHA = '0846e82cc78de3813e895181d63eb983ef6431eacb96c212a6e762903791e6f9'
OBSERVER = E / 'observe-hol-reconnect-v3.py'
OBSERVER_SHA = '3bed35c6e0250d203a1ef437c95dbd8706d501ef24714df91944efbf68c829bd'
OBS = OUT / 'derivation-observation.json'
PEER = C / 'hol-remaining100-independent-recovery-review-v2.json'


def need(value, message):
    if not value:
        raise ValueError(message)


def bootstrap(path, expected):
    need(path.is_absolute() and path.resolve(strict=True) == path
         and all(not p.endswith('.env') for p in path.parts), 'canonical source')
    a = path.lstat()
    need(stat.S_ISREG(a.st_mode) and a.st_nlink == 1, 'single-link source')
    data = path.read_bytes()
    b = path.lstat()
    need(all(getattr(a, 'st_' + k) == getattr(b, 'st_' + k)
             for k in ('dev', 'ino', 'mode', 'nlink', 'size', 'mtime_ns', 'ctime_ns'))
         and hashlib.sha256(data).hexdigest() == expected, 'source changed')
    return data


def write(path, value):
    data = (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()
    with path.open('xb') as stream:
        stream.write(data); stream.flush(); os.fsync(stream.fileno())
    return {'path': str(path), 'sha256': hashlib.sha256(data).hexdigest()}


def main():
    need(sys.flags.isolated and sys.dont_write_bytecode and sys.flags.optimize == 0
         and len(sys.argv) == 5, 'self/derivation/peer/preparer-review SHA arguments required')
    self_sha, obs_sha, peer_sha, review_sha = sys.argv[1:]
    need(all(re.fullmatch('[0-9a-f]{64}', h) for h in sys.argv[1:]), 'exact hashes required')
    bootstrap(Path(__file__), self_sha)
    need(not os.path.lexists(ISSUE) and not os.path.lexists(CERT), 'exclusive new issuance')
    raw = bootstrap(GUARD, GUARD_SHA)
    names = {'require', 'regular_bytes'}
    nodes = [n for n in ast.parse(raw).body if isinstance(n, ast.FunctionDef) and n.name in names]
    need({n.name for n in nodes} == names, 'bootstrap reader closure')
    ns = {'Path': Path, 'hashlib': hashlib, 'os': os, 'stat': stat}
    exec(compile(ast.Module(body=nodes, type_ignores=[]), str(GUARD), 'exec'), ns)
    reader = ns['regular_bytes']
    prep = {'__name__': '_root_issuer_preparer', '__file__': str(PREP), '_READ_CHECKED': reader}
    exec(compile(reader(PREP, PREP_SHA), str(PREP), 'exec'), prep)
    guard = prep['load_functions']()
    same, strict = prep['same'], prep['strict_json']
    snapshot = prep['FiniteMetadata'](reader)
    for path, h in ((GUARD, GUARD_SHA), (PREP, PREP_SHA), (ASSEMBLER, ASSEMBLER_SHA),
                    (OBSERVER, OBSERVER_SHA), (Path(__file__), self_sha)):
        snapshot.file(path, h)
    review = snapshot.json(PREP_REVIEW, review_sha)
    need(review['schema'] == 'hol_completed_audit_root_preparer_root_source_review_v4'
         and review['issuer'] == 'root' and review['source_review_passed'] is True
         and review['blocking_findings'] == [] and review['execution_authorization'] is False
         and review['proof_acceptance'] is False and review['full_port_complete'] is False,
         'reviewed source prerequisite')
    need(review['checked_files'].get(str(PREP)) == PREP_SHA, 'preparer omitted from review')
    snapshot.merge(review['checked_files'])
    obs = snapshot.json(OBS, obs_sha)
    need(obs['schema'] == 'hol_remaining100_reconnect_root_derivation_observation_v2'
         and obs['issuer'] == 'root' and obs['all_finite_inputs_reread_unchanged'] is True
         and obs['actual_receipt_parents_match_recorded_runners'] is True
         and obs['all_later_jobs_listed'] is True and obs['proof_acceptance'] is False
         and obs['full_port_complete'] is False, 'root derivation prerequisites')
    need(obs['input_pins'].get(str(OBSERVER)) == OBSERVER_SHA
         and obs['input_pins'].get(str(PREP)) == PREP_SHA, 'derivation source differs')
    snapshot.merge(obs['input_pins'])
    old = snapshot.document(obs['old_certificate'])
    old_bytes = reader(obs['old_certificate']['path'], obs['old_certificate']['sha256'])
    plan = snapshot.document(old['producer_plan'])
    context = guard['validate_recovery'](snapshot, old, plan, same, strict)
    peer_ref = {'path': str(PEER), 'sha256': peer_sha}
    peer = snapshot.document(peer_ref)
    peer_time = guard['validate_peer'](peer, old['root_metadata_observation'], snapshot, same)
    need(peer_time >= guard['timestamp'](obs['recorded_utc'])
         and peer['checked_files'].get(str(OBS)) == obs_sha, 'new actual peer chronology/binding')
    need(all(peer['checked_files'].get(p) == h for p, h in obs['input_pins'].items()),
         'independent peer omitted derivation inputs')
    leaders = copy.deepcopy(context['leaders'])
    jobs, pids = obs['later_jobs'], list(obs['all_known_launcher_pids'])
    checked_controls = list(pids)
    guard['verify_later_jobs'](snapshot, jobs, guard['timestamp'](old['recorded_utc']), leaders, checked_controls, same, strict)
    need(set(checked_controls) == set(pids), 'later control omitted from canonical PID union')
    need(same(leaders, obs['leaders']) and len(leaders) == 233 and len(pids) == 14,
         'current complete derived history differs')
    draft = copy.deepcopy(old)
    draft.update(later_jobs=jobs, all_known_launcher_pids=pids, independent_recovery_review=peer_ref)
    prep['collect_later_inputs'](snapshot, draft, guard['BASE_GATE'])
    snapshot.finish()
    assembler = {'__name__': '_root_pure_assembler', '__file__': str(ASSEMBLER)}
    exec(compile(reader(ASSEMBLER, ASSEMBLER_SHA), str(ASSEMBLER), 'exec'), assembler)
    ISSUE.mkdir()
    try:
        absence = guard['scan_groups'](leaders)
    except guard['GroupScanRefusal'] as error:
        write(ISSUE / 'failed-absence.json', error.report)
        raise
    absent = not any(row['pid'] in pids for row in absence['observations'])
    if not absent:
        write(ISSUE / 'failed-known-pid-absence.json', absence)
    need(absent, 'known control PID remains')
    absence.update(schema='hol_remaining100_recovered_root_absence_v1', leaders=leaders,
                   all_known_launcher_pids=pids, proof_acceptance=False, full_port_complete=False)
    absence_ref = write(ISSUE / 'fresh-root-absence.json', absence)
    issued = datetime.datetime.now(datetime.timezone.utc).isoformat()
    certificate = assembler['assemble'](old_bytes, jobs, pids, peer_ref, absence_ref, issued, 11972)
    new_context = guard['validate_recovery'](snapshot, certificate, plan, same, strict)
    need(same(new_context['leaders'], leaders) and set(new_context['required_absent_pids']) == set(pids),
         'final guard union differs')
    snapshot.finish()
    certificate_ref = write(CERT, certificate)
    write(ISSUE / 'issuance-observation.json', {'schema': 'hol_reconnect_root_issuance_observation_v2',
        'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'certificate': certificate_ref, 'derivation': {'path': str(OBS), 'sha256': obs_sha},
        'independent_review': peer_ref, 'fresh_absence': absence_ref,
        'guard_context': new_context, 'input_pins': snapshot.files, 'input_observations': snapshot.observations,
        'full_guard_validation_before_and_after': True, 'all_finite_inputs_reread_unchanged': True,
        'direct_tool_terminal_collected': False, 'parent_exit_reobserved': False,
        'actual_proof_or_archive_job_started': False, 'proof_acceptance': False, 'full_port_complete': False})
    print(json.dumps({'certificate': certificate_ref, 'leaders': len(leaders), 'known_pids': pids,
                      'actual_job_started': False, 'admission_scope': certificate['admission_scope']}))


if __name__ == '__main__':
    main()
