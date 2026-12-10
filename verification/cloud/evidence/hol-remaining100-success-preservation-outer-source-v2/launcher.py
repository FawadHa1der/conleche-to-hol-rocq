"""Source-only outer collection for exact successful producer/auditor byte preservation."""
import ast
import base64
import contextlib
import datetime
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
E = C / 'evidence'
HERE = E / 'hol-remaining100-success-preservation-source-v1'
SELF = E / 'hol-remaining100-success-preservation-outer-source-v2/launcher.py'
OUT = E / 'hol-remaining100-success-preservation-outer-v1'
REVIEW = C / 'hol-remaining100-success-preservation-outer-root-disposition-v2.json'
RECIPE = HERE / 'launch-recipe.json'
RECIPE_SHA = '4f54118ba48fe0bc6d0b4a87a45b2472a4890736b498babc7087bc1e99b0d1dc'
WORKER = HERE / 'worker.py'
WORKER_SHA = '6af183d052e5f2f3b8261652e70835b51eaa22b6b7c548a437885e7bfa7dd6a3'
GUARD = E / 'guard-hol-remaining100-completed-audit-v3.py'
GUARD_SHA = '78662532b88691c4624dbd4f79e421cf3078fb819d2d102100dd5e5a4738d902'
RUNNER = C / 'linux_job.py'
RUNNER_SHA = 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'
ABSENCE = E / 'hol-remaining100-completed-audit-root-finalization-v1/fresh-post-peer-absence.json'
ABSENCE_SHA = 'fba615ff66ced4d80b9cae5e64be13078458e25beea8db709cb05ac146e3cb36'
PYTHON = '/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
PYTHON_SHA = 'fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'
ROOT_ACCEPTANCE = C / 'hol-linux-math-prefix342-root-acceptance-v1.json'
ROOT_ACCEPTANCE_SHA = 'ff36862d820420ef2c448b325638b73f0e8d1809bb941b702ec783c7163f4f5b'


def require(value, message):
    if not value: raise ValueError(message)


def checked(path, digest):
    """Bootstrap canonical single-link read before selecting any pinned helper AST."""
    require(type(digest) is str and re.fullmatch('[0-9a-f]{64}', digest) is not None, 'SHA256 required')
    raw = str(path); path = Path(raw)
    require(path.is_absolute() and str(path) == raw and '..' not in path.parts
            and all(p != '.env' and not p.endswith('.env') for p in path.parts), 'canonical non-env path')
    def identity(s):
        return tuple(getattr(s, 'st_' + k) for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns'))
    parents = {}
    for p in reversed(path.parents):
        s = p.lstat(); require(stat.S_ISDIR(s.st_mode) and p.resolve(strict=True) == p, 'real canonical ancestor')
        parents[p] = (s.st_dev,s.st_ino,s.st_mode,s.st_nlink)
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and path.resolve(strict=True) == path, 'single-link file')
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
    try:
        require(identity(os.fstat(fd)) == identity(before), 'opened identity differs')
        chunks = []
        while block := os.read(fd, 1048576): chunks.append(block)
        require(identity(os.fstat(fd)) == identity(before), 'opened identity changed')
    finally: os.close(fd)
    require(identity(path.lstat()) == identity(before), 'path changed')
    for p, old in parents.items():
        s = p.lstat(); require((s.st_dev,s.st_ino,s.st_mode,s.st_nlink) == old and p.resolve(strict=True) == p, 'ancestor changed')
    raw = b''.join(chunks)
    require(hashlib.sha256(raw).hexdigest() == digest, 'source bytes differ')
    return raw


def selected(source, path, names, namespace):
    tree = ast.parse(source, filename=str(path))
    nodes = [n for n in tree.body if isinstance(n, (ast.FunctionDef, ast.ClassDef)) and n.name in names]
    require({n.name for n in nodes} == set(names) and len(nodes) == len(names), 'exact helper definitions')
    exec(compile(ast.Module(body=nodes, type_ignores=[]), str(path), 'exec', dont_inherit=True, optimize=0), namespace)


def helpers():
    ns = {'Path':Path,'os':os,'stat':stat,'hashlib':hashlib,'contextlib':contextlib,
          'json':json,'math':math,'re':re,'datetime':datetime,
          'STAT_KEYS':('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')}
    selected(checked(WORKER, WORKER_SHA), WORKER,
             ('need','same','strict_json','lexical','ancestors','stat_identity','opened','row','file_bytes'), ns)
    selected(checked(GUARD, GUARD_SHA), GUARD,
             ('require','integer','leader','identity_key','parse_observation','GroupScanRefusal',
              'parse_fresh_proc_stat','scan_groups','utc','timestamp'), ns)
    selected(checked(RUNNER, RUNNER_SHA), RUNNER, ('memory_sample',), ns)
    return ns


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False)


def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def save(name, value):
    with (OUT / name).open('xb') as f:
        f.write((canonical(value) + '\n').encode()); f.flush(); os.fsync(f.fileno())


def reference(path, digest):
    return {'path':str(path),'sha256':digest}


def validate_disposition(value, source_sha, h, now):
    fields = ('schema issuer issued_utc source_review_passed blocking_findings checked_files '
              'independent_source_review one_shot serial_slot_assigned '
              'no_intervening_actual_jobs_since_pinned_absence proof_acceptance full_port_complete')
    require(type(value) is dict and set(value) == set(fields.split()), 'closed root disposition')
    require(value['schema'] == 'hol_remaining100_success_preservation_outer_root_disposition_v1'
            and value['issuer'] == 'root' and value['source_review_passed'] is True
            and value['blocking_findings'] == [], 'root source review')
    for key in ('one_shot','serial_slot_assigned','no_intervening_actual_jobs_since_pinned_absence'):
        require(value[key] is True, 'one-shot serial admission assertion ' + key)
    require(value['proof_acceptance'] is False and value['full_port_complete'] is False, 'no proof acceptance')
    issued = h['timestamp'](value['issued_utc'])
    require(0 <= (now - issued).total_seconds() <= 120, 'fresh activation timestamp')
    pins = {str(SELF):source_sha,str(RECIPE):RECIPE_SHA,str(WORKER):WORKER_SHA,str(GUARD):GUARD_SHA,
            str(RUNNER):RUNNER_SHA,str(ABSENCE):ABSENCE_SHA,str(ROOT_ACCEPTANCE):ROOT_ACCEPTANCE_SHA}
    require(type(value['checked_files']) is dict and all(value['checked_files'].get(p) == d for p,d in pins.items()),
            'source disposition pins differ')
    peer = value['independent_source_review']
    require(type(peer) is dict and set(peer) == {'path','sha256'}
            and value['checked_files'].get(peer['path']) == peer['sha256'], 'outer peer review not pinned')
    peer_value=h['strict_json'](h['file_bytes'](Path(peer['path']),peer['sha256']))
    require(peer_value['source_review_passed'] is True and peer_value['blocking_findings']==[]
            and peer_value['proof_acceptance'] is False and peer_value['full_port_complete'] is False,
            'independent source review not clear')
    return pins


def validate_retained_absence(value, h):
    require(value['schema'] == 'hol_remaining100_completed_audit_root_absence_v3'
            and value['proof_acceptance'] is False and value['full_port_complete'] is False, 'retained absence scope')
    leaders = value['leaders']; pids = value['all_known_launcher_pids']
    require(type(leaders) is list and len(leaders) == 234
            and len({h['identity_key'](r) for r in leaders}) == 234
            and len({r['pgrp'] for r in leaders}) == 234, 'exact prior leader set')
    require(h['same'](value['groups'], sorted(r['pgrp'] for r in leaders)), 'exact prior group list')
    require(type(pids) is list and len(pids) == len(set(pids)) == 16
            and all(type(p) is int and p > 0 for p in pids), 'exact known control PIDs')
    require(all(value[k] == [] for k in ('members','errors','disappeared')), 'retained scan incomplete')
    rows = [h['parse_observation'](r) for r in value['observations']]
    require(rows and len({r['pid'] for r in rows}) == len(rows)
            and all(r['pgrp'] not in value['groups'] and r['pid'] not in pids for r in rows), 'retained absence inconsistent')
    return leaders, pids


def fresh_absence(leaders, pids, h):
    scan = h['scan_groups'](leaders)
    scan.update(schema='hol_remaining100_success_preservation_fresh_absence_v1',
                leaders=leaders, all_known_launcher_pids=pids, proof_acceptance=False, full_port_complete=False)
    if any(r['pid'] in pids for r in scan['observations']):
        raise h['GroupScanRefusal'](scan)
    return scan


def process_identity(pid, h):
    raw = Path('/proc/' + str(pid) + '/stat').read_text()
    value = h['parse_fresh_proc_stat'](str(pid), raw)
    fields = raw.rstrip('\n').rpartition(') ')[2].split(' ')
    value.update(ppid=int(fields[1]), session=int(fields[3]))
    return value


def validate_receipt(value, recipe, started, ended, code, h):
    require(type(value['schema']) is int and value['schema'] == 1
            and value['runner_sha256'] == RUNNER_SHA and value['scope'] == 'command execution evidence only', 'receipt origin')
    require(h['same'](value['command'], recipe['worker_command_argv'])
            and h['same'](value['inputs'], recipe['exact_input_sha256']), 'complete exact receipt inputs/command')
    require(type(value['exit_code']) is int and value['exit_code'] >= 0
            and value['status'] in ('command_passed_not_proof_accepted','command_failed','resource_stopped')
            and ((value['exit_code'] == 0) == (value['status'] == 'command_passed_not_proof_accepted'))
            and ((code == 0) == (value['status'] == 'command_passed_not_proof_accepted')), 'receipt/runner terminal differs')
    require(h['timestamp'](started) <= h['timestamp'](value['started_utc']) <= h['timestamp'](value['finished_utc'])
            <= h['timestamp'](ended), 'receipt chronology')
    require(value['proof_acceptance'] is False and value['full_port_complete'] is False, 'receipt no acceptance')
    h['leader'](value['leader'])


def collect_receipt(raw, recipe, started, ended, code, h, runner_control_pid):
    report = h['strict_json'](raw)
    require(type(report) is dict and set(report) == {'attempt','status','failure'}, 'exact runner terminal record')
    path = h['lexical'](report['attempt']); jobs = Path(recipe['job_evidence_root'])
    require(path.parent == jobs and re.fullmatch(r'[0-9]{8}T[0-9]{6}-[0-9a-f]{32}', path.name), 'finite new attempt path')
    h['ancestors'](path)
    require(stat.S_ISDIR(path.lstat().st_mode) and path.resolve(strict=True) == path, 'real new attempt')
    require({p.name for p in jobs.iterdir()} == {path.name}, 'one complete new attempt only')
    receipt_path = path / 'receipt.json'; row = h['row'](str(receipt_path))
    value = h['strict_json'](h['file_bytes'](receipt_path, row['sha256']))
    validate_receipt(value, recipe, started, ended, code, h)
    require(value['leader']['ppid']==runner_control_pid, 'receipt leader parent must equal recorded runner')
    require(value['status'] == report['status'] and h['same'](value['failure'], report['failure']), 'runner report differs from receipt')
    return [reference(receipt_path, row['sha256'])]


def main():
    require(sys.flags.isolated and sys.flags.ignore_environment and sys.flags.no_user_site
            and sys.flags.optimize == 0 and sys.dont_write_bytecode, 'isolated unoptimized Python -I -B')
    require(len(sys.argv) == 3, 'source SHA and root disposition SHA required')
    source_sha, disposition_sha = sys.argv[1:]
    checked(SELF, source_sha); checked(PYTHON, PYTHON_SHA)
    require(str(Path(sys.executable).resolve(strict=True)) == PYTHON, 'selected interpreter')
    for name, value in os.environ.items():
        require(not value or not (name.startswith(('LD_','DYLD_')) or name in
                ('PYTHONPATH','PYTHONHOME','PYTHONSTARTUP','PYTHONOPTIMIZE',
                 'COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM','GLIBC_TUNABLES')), 'active override ' + name)
    h = helpers(); recipe = h['strict_json'](checked(RECIPE, RECIPE_SHA))
    review = h['strict_json'](checked(REVIEW, disposition_sha))
    started = utc(); source_ref = reference(SELF, source_sha); review_ref = reference(REVIEW, disposition_sha)
    validate_disposition(review, source_sha, h, h['timestamp'](started))
    checked(ROOT_ACCEPTANCE, ROOT_ACCEPTANCE_SHA)
    prior = h['strict_json'](checked(ABSENCE, ABSENCE_SHA)); leaders, pids = validate_retained_absence(prior, h)
    require(len(recipe['exact_input_sha256']) == 1524, 'exact input census')
    require(recipe['worker']['sha256'] == WORKER_SHA and recipe['runner']['sha256'] == RUNNER_SHA, 'recipe source pins')
    destinations = (OUT, Path(recipe['job_evidence_root']), Path(recipe['destination']))
    for path in destinations:
        h['lexical'](str(path)); h['ancestors'](path)
        require(not os.path.lexists(path), 'occupied output generation ' + str(path))
    OUT.mkdir(mode=0o700)
    runner = None; runner_code = None; error = None; receipt_refs = []; scan = None; runner_identity = None
    launcher_identity = None
    transcript = OUT / 'runner-combined-output.bin'
    try:
        launcher_identity = process_identity(os.getpid(), h)
        launch = {'schema':'hol_remaining100_success_preservation_outer_launch_start_v1',
                  'started_utc':started,'recorded_utc':utc(),'launcher_pid':os.getpid(),'launcher_identity':launcher_identity,
                  'source':source_ref,'root_disposition':review_ref,'recipe':reference(RECIPE,RECIPE_SHA),
                  'command_argv':recipe['runner_command_argv'],'cwd':str(ROOT),
                  'proof_acceptance':False,'full_port_complete':False}
        save('launch-start.json', launch)
        observations = {}
        for path, digest in recipe['exact_input_sha256'].items():
            item = h['row'](path)
            require(item['kind'] == 'file' and item['sha256'] == digest, 'finite preflight input differs')
            observations[path] = item
        save('input-observations.json', observations)
        scan = fresh_absence(leaders, pids, h); save('fresh-absence.json', scan)
        memory = h['memory_sample'](); disk = shutil.disk_usage(ROOT)
        resources = {'recorded_utc':utc(),'memory':memory,'disk_free_bytes':disk.free,
                     'minimum_headroom_bytes':9*2**30,'minimum_free_disk_bytes':4*2**30,
                     'proof_acceptance':False,'full_port_complete':False}
        save('resources.json', resources)
        require(memory['effective_headroom_bytes'] >= 9*2**30 and disk.free >= 4*2**30, 'insufficient fixed headroom/disk')
        validate_disposition(review, source_sha, h, datetime.datetime.now(datetime.timezone.utc))
        for path in destinations[1:]: require(not os.path.lexists(path), 'output appeared before dispatch')
        with transcript.open('xb') as output:
            dispatch = utc()
            runner = subprocess.Popen(recipe['runner_command_argv'], cwd=ROOT, stdout=output, stderr=subprocess.STDOUT)
            identity = process_identity(runner.pid, h); runner_identity = identity
            require(identity['ppid'] == os.getpid(), 'runner parent differs')
            save('runner-start.json', {'schema':'hol_remaining100_success_preservation_runner_start_v1',
                 'dispatch_started_utc':dispatch,'recorded_utc':utc(),'launcher_pid':os.getpid(),'runner_pid':runner.pid,
                 'runner_identity':identity,'proof_acceptance':False,'full_port_complete':False})
            runner_code = runner.wait(); output.flush(); os.fsync(output.fileno())
        raw = transcript.read_bytes()
        receipt_refs = collect_receipt(raw, recipe, started, utc(), runner_code, h, runner.pid)
    except BaseException as exc:
        error = {'type':type(exc).__name__,'message':str(exc)}
        if hasattr(exc, 'report'): save('refused-absence.json', exc.report)
        if runner is not None: runner_code = runner.wait()
    raw = transcript.read_bytes() if transcript.exists() else b''
    outcome = {'schema':'hol_remaining100_success_preservation_outer_outcome_v1',
        'started_utc':started,'finished_utc':utc(),'launcher_pid':os.getpid(),
        'runner_exit_code':runner_code,
        'outer_exit_code':0 if error is None and runner_code == 0 and receipt_refs else 1,
        'source':source_ref,'root_disposition':review_ref,'recipe':reference(RECIPE,RECIPE_SHA),
        'error':error,'receipt_refs':receipt_refs,'all_command_receipts_listed':bool(receipt_refs),
        'unrecorded_child_group_identity':runner is not None and not bool(receipt_refs),
        'runner_combined_output':{'path':str(transcript),'exists':transcript.exists(),'byte_count':len(raw),
             'sha256':hashlib.sha256(raw).hexdigest(),'encoding':'base64','data':base64.b64encode(raw).decode('ascii')},
        'direct_tool_terminal_collected':False,'root_terminal_verification':None,
        'proof_acceptance':False,'full_port_complete':False}
    if launcher_identity is not None: outcome['launcher_identity']=launcher_identity
    outcome['control_pids']=[os.getpid()]
    if runner is not None:
        outcome['runner_pid']=runner.pid
        outcome['control_pids'].append(runner.pid)
        if runner_identity is not None: outcome['runner_identity']=runner_identity
    outcome['later_history_role']='ordinary_proof_or_audit'
    outcome['scope']='byte preservation and full readback; no compiler or mathematical acceptance'
    outcome['compiler_launch_authorized']=False
    save('outer-outcome.json', outcome)
    print(canonical(outcome), flush=True)
    return outcome['outer_exit_code']


if __name__ == '__main__': raise SystemExit(main())
