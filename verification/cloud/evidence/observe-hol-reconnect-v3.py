"""Root finite derivation observation; no certificate, process scan or proof job."""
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
GUARD = E / 'guard-hol-remaining100-completed-audit-v3.py'
GUARD_SHA = '78662532b88691c4624dbd4f79e421cf3078fb819d2d102100dd5e5a4738d902'
PREP = E / 'prepare-hol-completed-audit-root-v4.py'
PREP_SHA = '235348cee54bffb1592450097ebe2b42937d2d5bbd1fc6f51a1358639c7124ef'
ASSEMBLER = E / 'hol-remaining100-reconnect-source-v2/assemble-certificate.py'
ASSEMBLER_SHA = '0846e82cc78de3813e895181d63eb983ef6431eacb96c212a6e762903791e6f9'
SNAPSHOT = C / 'hol_remaining100_snapshot_v2.py'
SNAPSHOT_SHA = '33f8e49a9fa0b7e3e96d9e05004236a213bf418c6bcf3a8879bc64ec384a35aa'
OLD = E / 'hol-remaining100-reconnect-v1/root-recovered-session.json'
OLD_SHA = 'd35e0aa7f00d6bd836e198d690e8d5e52d6a7ae5a7e1ff8493473bcac0576dea'
ACCEPT = C / 'hol-completed-audit-preservation-root-acceptance-v1.json'
ACCEPT_SHA = '06df4332dd83ba0f9ef61d30ccf7c7788d67c58142d4525ce11652719bb5d9e3'
SOURCE_REVIEW = C / 'hol-remaining100-reconnect-root-source-review-v2.json'
SOURCE_REVIEW_SHA = '2dc23e7e2f0d58736df251659c3ee6675cabf57e41f0b654d46615d8902d5d24'


def need(value, message):
    if not value:
        raise ValueError(message)


def bootstrap(path, expected):
    path = Path(path)
    need(path.is_absolute() and path.resolve(strict=True) == path
         and all(p != '.env' and not p.endswith('.env') for p in path.parts), 'canonical source')
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1, 'single-link source')
    data = path.read_bytes()
    after = path.lstat()
    need(all(getattr(before, 'st_' + k) == getattr(after, 'st_' + k)
             for k in ('dev','ino','mode','nlink','size','mtime_ns','ctime_ns'))
         and hashlib.sha256(data).hexdigest() == expected, 'source changed')
    return data


def main():
    need(sys.flags.isolated and sys.dont_write_bytecode and sys.flags.optimize == 0
         and len(sys.argv) == 2, 'isolated root helper plus exact self SHA required')
    need(not os.path.lexists(OUT), 'exclusive new derivation directory')
    source_sha = sys.argv[1]
    bootstrap(Path(__file__), source_sha)
    raw = bootstrap(GUARD, GUARD_SHA)
    names = {'require', 'regular_bytes'}
    nodes = [n for n in ast.parse(raw).body if isinstance(n, ast.FunctionDef) and n.name in names]
    need({n.name for n in nodes} == names, 'bootstrap reader functions')
    reader_ns = {'Path': Path, 'hashlib': hashlib, 'os': os, 'stat': stat}
    exec(compile(ast.Module(body=nodes, type_ignores=[]), str(GUARD), 'exec'), reader_ns)
    reader = reader_ns['regular_bytes']
    prep = {'__name__': '_root_derivation_preparer', '__file__': str(PREP), '_READ_CHECKED': reader}
    exec(compile(reader(PREP, PREP_SHA), str(PREP), 'exec'), prep)
    guard = prep['load_functions']()
    helper = {'json': json, 'math': math}
    nodes = [n for n in ast.parse(reader(SNAPSHOT, SNAPSHOT_SHA)).body
             if isinstance(n, ast.FunctionDef) and n.name in {'same_json', 'strict_json_loads'}]
    need(len(nodes) == 2, 'strict JSON helpers')
    exec(compile(ast.Module(body=nodes, type_ignores=[]), str(SNAPSHOT), 'exec'), helper)
    same, strict = helper['same_json'], helper['strict_json_loads']
    assembler = {'__name__': '_root_derivation_assembler', '__file__': str(ASSEMBLER)}
    exec(compile(reader(ASSEMBLER, ASSEMBLER_SHA), str(ASSEMBLER), 'exec'), assembler)
    snapshot = prep['FiniteMetadata'](reader)
    for p, h in ((GUARD, GUARD_SHA), (PREP, PREP_SHA), (ASSEMBLER, ASSEMBLER_SHA),
                 (SNAPSHOT, SNAPSHOT_SHA), (Path(__file__), source_sha)):
        snapshot.file(p, h)
    review = snapshot.json(SOURCE_REVIEW, SOURCE_REVIEW_SHA)
    need(review['source_review_passed'] is True and review['blocking_findings'] == [], 'root source review')
    snapshot.merge(review['checked_files'])
    accepted = snapshot.json(ACCEPT, ACCEPT_SHA)
    need(accepted['preservation_accepted'] is True and accepted['blocking_findings'] == []
         and accepted['proof_acceptance'] is False and accepted['full_port_complete'] is False,
         'actual root preservation acceptance')
    snapshot.merge(accepted['checked_files'])
    peer = snapshot.document(accepted['independent_actual_review'])
    need(peer['review_passed'] is True and peer['blocking_findings'] == []
         and peer['actual_guarded_archive_decoder_session'] == 11972, 'actual independent preservation review')
    snapshot.merge(peer['checked_files'])
    old = snapshot.json(OLD, OLD_SHA)
    plan = snapshot.document(old['producer_plan'])
    context = guard['validate_recovery'](snapshot, old, plan, same, strict)
    jobs, records = [], []
    roots = [(82422, E/'hol-remaining100-completed-audit-outer-v2', E/'hol-remaining100-completed-audit-outer-v2'),
             (52489, E/'hol-completed-audit-failure-preservation-root-launch-v1', E/'hol-completed-audit-failure-preservation-outer-v1'),
             (11972, E/'hol-completed-audit-portable-root-launch-v1', E/'hol-completed-audit-portable-outer-v1')]
    def existing(path):
        # These are exactly the three closed actual job metadata roots above.
        with path.open('rb') as stream:
            digest = hashlib.file_digest(stream, 'sha256').hexdigest()
        snapshot.file(path, digest)
        return {'path': str(path), 'sha256': digest}
    for session, collection_root, outer_root in roots:
        known = assembler['KNOWN'][session]
        job = {'session_id': session, 'collection': existing(collection_root/'tool-terminal-collection.json'),
               'outcome': existing(outer_root/'outer-outcome.json'), 'launch_start': existing(outer_root/'launch-start.json'),
               'receipt_refs': copy.deepcopy(known['receipt_refs']), 'all_command_receipts_listed': True,
               'unrecorded_child_group_identity': False}
        for key, value in known.items():
            need(same(job[key], value), 'known later-job pin changed')
        outcome = snapshot.document(job['outcome'])
        receipts = [snapshot.document(r) for r in job['receipt_refs']]
        for receipt in receipts:
            need(type(outcome['runner_pid']) is int and receipt['leader']['ppid'] == outcome['runner_pid'],
                 'actual receipt parent differs from recorded runner')
        records.append({'launch_start': snapshot.document(job['launch_start']), 'outcome': outcome, 'receipts': receipts})
        jobs.append(job)
    pids = assembler['control_pids'](old['all_known_launcher_pids'], records)
    leaders = copy.deepcopy(context['leaders'])
    last = guard['verify_later_jobs'](snapshot, jobs, guard['timestamp'](old['recorded_utc']),
                                    leaders, list(pids), same, strict)
    draft = copy.deepcopy(old)
    draft.update(later_jobs=jobs, all_known_launcher_pids=pids)
    later = prep['collect_later_inputs'](snapshot, draft, guard['BASE_GATE'])
    need(len(leaders) == 124 + 106 + later['later_receipt_count'] == 233
         and len(pids) == 14, 'complete currently known history')
    old_absence_ref = peer['final_historical_absence']
    old_absence = snapshot.json(old_absence_ref['path'], old_absence_ref['sha256'])
    need(same(old_absence['leaders'], leaders) and same(old_absence['all_known_launcher_pids'], pids),
         'historical final union differs')
    snapshot.finish()
    record = {'schema': 'hol_remaining100_reconnect_root_derivation_observation_v2', 'issuer': 'root',
        'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'old_certificate': {'path': str(OLD), 'sha256': OLD_SHA},
        'original_root_metadata_observation': old['root_metadata_observation'],
        'source_review': {'path': str(SOURCE_REVIEW), 'sha256': SOURCE_REVIEW_SHA},
        'preservation_root_acceptance': {'path': str(ACCEPT), 'sha256': ACCEPT_SHA},
        'independent_preservation_review': accepted['independent_actual_review'],
        'input_pins': snapshot.files, 'input_observations': snapshot.observations,
        'later_jobs': jobs, 'leaders': leaders, 'all_known_launcher_pids': pids,
        'last_actual_collection_utc': last.isoformat(), 'original106_and_known8_guard_validated': True,
        'actual_later_jobs_guard_validated': True, 'all_later_jobs_listed': True,
        'actual_receipt_parents_match_recorded_runners': True, 'all_finite_inputs_reread_unchanged': True,
        'new_independent15_key_review': None, 'new_post_review_absence': None, 'new_certificate': None,
        'direct_tool_terminal_collected': False, 'parent_exit_reobserved': False,
        'admission_scope': 'independent_read_only_completed_auditor_only',
        'proof_acceptance': False, 'full_port_complete': False}
    OUT.mkdir()
    path = OUT/'derivation-observation.json'
    with path.open('x') as stream:
        json.dump(record, stream, sort_keys=True, indent=2, allow_nan=False)
        stream.write('\n'); stream.flush(); os.fsync(stream.fileno())
    print(json.dumps({'observation': str(path), 'sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
                      'files': len(snapshot.files), 'leaders': len(leaders), 'pids': pids,
                      'actual_proof_or_archive_job_started': False, 'certificate_issued': False}))


if __name__ == '__main__':
    main()
