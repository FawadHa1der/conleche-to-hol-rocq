"""Finite root metadata observation after collected failed audit82422; no archive."""
import ast
import base64
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import stat

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
OUTER = CLOUD / 'evidence/hol-remaining100-completed-audit-outer-v2'
PREP = CLOUD / 'evidence/hol-remaining100-completed-audit-activation-v2'
AUDIT = CLOUD / 'evidence/hol-remaining100-completed-audit-actual-v2'
JOBS = Path('/workspace/.proof-native/hol-remaining100-completed-audit-jobs-v2')
ATTEMPT = JOBS / '20261210T145512-ecd6e02c54944364a6dca4eba4f90fd4'
DEST = CLOUD / 'evidence/hol-completed-audit-failed-observation-v1'
GUARD = CLOUD / 'evidence/guard-hol-remaining100-completed-audit-v2.py'
GUARD_SHA = 'd7bbef9e4bb2f28865fe20d1081187117dbe7e9d94c8620050d759af1115a3b1'
CERT = CLOUD / 'evidence/hol-remaining100-reconnect-v1/root-recovered-session.json'


def need(v, msg):
    if not v: raise ValueError(msg)


def read(p):
    return json.loads(Path(p).read_bytes())


def sha(p):
    with Path(p).open('rb') as stream: return hashlib.file_digest(stream, 'sha256').hexdigest()


def save(p, obj):
    with Path(p).open('x') as stream:
        json.dump(obj, stream, sort_keys=True, indent=2, allow_nan=False)
        stream.write('\n'); stream.flush(); os.fsync(stream.fileno())


def metadata(p):
    need(p.is_absolute() and p.resolve(strict=True) == p and p.name != '.env'
         and p.suffix != '.env', 'canonical non-env path')
    st = p.lstat()
    need(stat.S_ISREG(st.st_mode) or stat.S_ISDIR(st.st_mode), 'regular file or directory only')
    kind = 'file' if stat.S_ISREG(st.st_mode) else 'directory'
    need(kind == 'directory' or st.st_nlink == 1, 'single-link file')
    row = {'path': str(p), 'kind': kind,
           **{k: getattr(st, 'st_' + k) for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')}}
    if kind == 'file': row['sha256'] = sha(p)
    end = p.lstat()
    need(all(getattr(end, 'st_' + k) == row[k] for k in
             ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')), 'changed during metadata read')
    return row


def main():
    need(not os.path.lexists(DEST), 'exclusive metadata observation')
    source = GUARD.read_bytes(); need(hashlib.sha256(source).hexdigest() == GUARD_SHA, 'guard source')
    wanted = {'require','integer','utc','GroupScanRefusal','parse_fresh_proc_stat','scan_groups'}
    nodes = [n for n in ast.parse(source).body if isinstance(n, (ast.FunctionDef, ast.ClassDef)) and n.name in wanted]
    need({n.name for n in nodes} == wanted, 'scanner function set')
    scope = {'Path': Path, 'datetime': datetime, 're': re}
    exec(compile(ast.Module(body=nodes, type_ignores=[]), str(GUARD), 'exec'), scope)
    terminal = read(OUTER / 'tool-terminal-collection.json')
    outcome = read(OUTER / 'outer-outcome.json')
    need(terminal['session_id'] == 82422 and terminal['tool'] == 'write_stdin'
         and terminal['arguments']['session_id'] == 82422
         and type(terminal['tool_result']['exit_code']) is int and terminal['tool_result']['exit_code'] == 1,
         'actual failed tool terminal')
    need(read(OUTER / 'tool-start.json')['tool_result']['session_id'] == 82422, 'actual start')
    need(json.loads(terminal['tool_result']['output']) == outcome and outcome['outer_exit_code'] == 1
         and outcome['runner_exit_code'] == 1 and outcome['error'] is None, 'failed outcome binding')
    raw = (OUTER / 'runner-combined-output.bin').read_bytes(); encoded = outcome['runner_combined_output']
    need(base64.b64decode(encoded['data'], validate=True) == raw
         and encoded['sha256'] == hashlib.sha256(raw).hexdigest() and encoded['byte_count'] == len(raw),
         'complete collected transcript')
    summary = json.loads(raw)
    need(summary['attempt'] == str(ATTEMPT) and summary['status'] == 'command_failed', 'one actual attempt')
    receipt = read(ATTEMPT / 'receipt.json')
    need(sha(ATTEMPT / 'receipt.json') == 'bb57155e92d574ea272015e2c90c6578989f5ab3f095dff1a4854f1a50e87f97', 'receipt pin')
    concrete = read(PREP / 'concrete.json')
    need(receipt['inputs'] == concrete['expected_input_sha256'] and len(receipt['inputs']) == 794,
         'exact declared inputs')
    need(receipt['command'] == concrete['guard_command_argv'] and receipt['exit_code'] == 1
         and receipt['status'] == 'command_failed', 'failed guard command')
    need(sorted(p.name for p in JOBS.iterdir()) == [ATTEMPT.name]
         and sorted(p.name for p in ATTEMPT.iterdir()) ==
         ['admission.json','command.log','receipt.json','request.json','samples.jsonl'], 'complete failed attempt membership')
    need(sorted(p.name for p in AUDIT.iterdir()) == ['guard-failure.json'], 'no auditor admission or report')
    failure = read(AUDIT / 'guard-failure.json')
    need(failure['exception'] == "ValueError: Invalid isoformat string: '2026-12-10 13:53:49 UTC'"
         and failure['prior_group_scan'] is None, 'exact pre-auditor guard refusal')
    cert = read(CERT); old = read(cert['fresh_absence']['path'])
    need(sha(CERT) == 'd35e0aa7f00d6bd836e198d690e8d5e52d6a7ae5a7e1ff8493473bcac0576dea'
         and sha(cert['fresh_absence']['path']) == cert['fresh_absence']['sha256'], 'old recovery boundary')
    leaders = [*old['leaders'], receipt['leader']]
    need(len(leaders) == 231 and len({r['pgrp'] for r in leaders}) == 231, 'all231 groups')
    known = sorted(set(cert['all_known_launcher_pids']) | {outcome['launcher_pid'], outcome['runner_pid']})
    DEST.mkdir()
    try: absence = scope['scan_groups'](leaders)
    except scope['GroupScanRefusal'] as error:
        save(DEST / 'absence-failure.json', error.report); raise
    need(all(row['pid'] not in known for row in absence['observations']), 'old control process remains')
    absence.update(schema='hol_completed_audit_failed_root_absence_v1', leaders=leaders,
                   all_known_launcher_pids=known, proof_acceptance=False, full_port_complete=False)
    save(OUTER / 'post-terminal-group-absence.json', absence)
    roots = {'job-evidence': JOBS, 'root-activation': PREP, 'outer': OUTER, 'child-audit': AUDIT}
    controls = {Path(p) for p in receipt['inputs']}
    controls.add(Path(__file__).resolve())
    def inventory():
        paths = {}
        for label, root in roots.items():
            paths[label] = root
            for p in sorted(root.rglob('*')): paths[label + '/' + str(p.relative_to(root))] = p
        for p in sorted(controls):
            if not any(p.is_relative_to(root) for root in roots.values()):
                paths['controls/' + str(p).lstrip('/')] = p
        return {k: metadata(p) for k,p in sorted(paths.items())}
    before = inventory()
    for p,h in receipt['inputs'].items(): need(sha(p) == h, 'declared input bytes changed')
    after = inventory(); need(after == before, 'complete finite inventory changed')
    save(DEST / 'inventory.json', before)
    save(DEST / 'observation.json', {
        'schema': 'hol_completed_audit_failed_root_metadata_observation_v1',
        'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'session_id': 82422, 'actual_command_count': 1, 'auditor_reached': False,
        'source_execution_boundary': 'Pinned guard failed in validate_missing_collection before auditor admission/dispatch; no independent exec tracing claimed.',
        'original42729_terminal_still_lost': True, 'new82422_terminal_collected': True,
        'tool_exit_code': 1, 'accepted_HOL_replay_units_unchanged': 242,
        'inventory': {'path': str(DEST / 'inventory.json'), 'sha256': sha(DEST / 'inventory.json')},
        'roots': {k:str(v) for k,v in roots.items()}, 'controls': sorted(str(p)for p in controls),
        'root_count': len(roots), 'member_count': len(before),
        'file_count': sum(r['kind'] == 'file' for r in before.values()),
        'file_bytes': sum(r['size'] for r in before.values() if r['kind'] == 'file'),
        'declared_input_count': len(receipt['inputs']), 'all_inputs_and_membership_reread_unchanged': True,
        'absence': {'path': str(OUTER / 'post-terminal-group-absence.json'), 'sha256': sha(OUTER / 'post-terminal-group-absence.json')},
        'whole_generation_preservation_complete': False, 'usable_as_origin': False,
        'proof_acceptance': False, 'full_port_complete': False})
    print(json.dumps({'observation_sha256': sha(DEST / 'observation.json'),
                      'inventory_sha256': sha(DEST / 'inventory.json'), 'members': len(before),
                      'file_bytes': sum(r['size']for r in before.values()if r['kind']=='file'),
                      'groups': len(leaders), 'known_control_pids': known}))


if __name__ == '__main__': main()
