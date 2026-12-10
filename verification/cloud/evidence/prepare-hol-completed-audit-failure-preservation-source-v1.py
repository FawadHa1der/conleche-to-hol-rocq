"""Prepare inert source/argv from retained metadata. Never follow original paths."""
from pathlib import Path
import hashlib
import json

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
OUT = C / 'evidence/hol-completed-audit-failure-preservation-source-v1'
OBS = C / 'evidence/hol-completed-audit-failed-observation-v1'
WORKER = C / 'evidence/preserve-hol-completed-audit-failure-v1.py'
RUNNER = C / 'linux_job.py'
PYTHON = '/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
PYTHON_SHA = 'fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'
DEST = C / 'evidence/hol-completed-audit-failure-preserved-v1'
JOBS = '/workspace/.proof-native/hol-completed-audit-failure-preservation-jobs-v1'
LOCK = '/workspace/.proof-linux/proof.lock'

GUARD = '''import hashlib,os,stat,sys
from pathlib import Path
def need(v,m):
    if not v:raise RuntimeError(m)
def identity(s):return tuple(getattr(s,"st_"+k)for k in ("mode","uid","gid","dev","ino","nlink","size","mtime_ns","ctime_ns"))
def bound(raw,digest,retain=True):
    need(type(raw)is str and type(digest)is str and len(digest)==64 and all(c in "0123456789abcdef"for c in digest),"source identity")
    p=Path(raw);need(p.is_absolute()and str(p)==raw and ".."not in p.parts and all(x!=".env"and not x.endswith(".env")for x in p.parts),"canonical non-env path")
    for a in reversed(p.parents):
        s=a.lstat();need(stat.S_ISDIR(s.st_mode)and not stat.S_ISLNK(s.st_mode)and a.resolve(strict=True)==a,"canonical real ancestor")
    before=p.lstat();need(stat.S_ISREG(before.st_mode)and before.st_nlink==1 and p.resolve(strict=True)==p,"single-link regular source")
    h=hashlib.sha256();chunks=[]
    with p.open("rb")as stream:
        need(identity(os.fstat(stream.fileno()))==identity(before),"opened source identity")
        while chunk:=stream.read(1048576):
            h.update(chunk)
            if retain:chunks.append(chunk)
        need(identity(os.fstat(stream.fileno()))==identity(before),"opened source changed")
    need(identity(p.lstat())==identity(before)and p.resolve(strict=True)==p and h.hexdigest()==digest,"source path/hash changed")
    return b"".join(chunks)
need(sys.flags.isolated and sys.flags.ignore_environment and sys.flags.no_user_site and sys.flags.optimize==0 and sys.dont_write_bytecode,"isolated unoptimized Python -I -B")
for name,value in os.environ.items():
    need(not value or not(name in ("PYTHONPATH","PYTHONHOME","PYTHONSTARTUP","PYTHONOPTIMIZE","COQPATH","ROCQPATH","OCAMLPARAM","OCAMLRUNPARAM","GLIBC_TUNABLES")or name.startswith(("LD_","DYLD_"))),"active override "+name)
need(str(Path(sys.executable).resolve(strict=True))=="PYTHON_PATH","selected interpreter")
bound("PYTHON_PATH","PYTHON_DIGEST",False)
need(len(sys.argv)>=3,"exact source path/hash arguments")
p,h=sys.argv[1:3];source=bound(p,h);sys.argv=[p,*sys.argv[3:]]
exec(compile(source,p,"exec",dont_inherit=True,optimize=0),{"__name__":"__main__","__file__":p,"__package__":None,"__spec__":None})
'''.replace('PYTHON_PATH', PYTHON).replace('PYTHON_DIGEST', PYTHON_SHA)


def digest(path, expected=None):
    path = Path(path)
    assert path.is_relative_to(ROOT) and path.resolve() == path
    raw = path.read_bytes(); sha = hashlib.sha256(raw).hexdigest()
    assert expected is None or sha == expected
    return {'path': str(path), 'sha256': sha, 'bytes': len(raw)}


def save(name, value):
    with (OUT / name).open('x') as stream:
        json.dump(value, stream, sort_keys=True, indent=2, allow_nan=False); stream.write('\n')
    return digest(OUT / name)


def main():
    OUT.mkdir(exist_ok=False)
    refs = [digest(OBS / name, expected) for name, expected in (
        ('observation.json', '4add016bf03cfc8b30bd0864ff3e45763800eddb1863fa50d27b18361a3aa921'),
        ('inventory.json', '79c63de0d86292bfcf0ac541b624179adf578ca742734ca98e23cf8fdf13760d'),
        ('tool-collection.json', '924b76a83360fbad8dd410b6f2aef9c36d6da10bd0f76f3fecb059fec448fb4c'))]
    inventory = json.loads((OBS / 'inventory.json').read_bytes())
    observation = json.loads((OBS / 'observation.json').read_bytes())
    assert len(inventory) == 819 and len(observation['controls']) == 795
    worker = digest(WORKER)
    runner = digest(RUNNER, 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6')
    baseline = digest(C / 'evidence/preserve-persistent-string-promotion-generation3-failure-v1.py',
                      '9e19cd84afd8f23ba7663f218b66716dff8a80c38761192d1a44e49b0c056975')
    with (OUT / 'exact-source-dispatch-guard.py.txt').open('x') as stream: stream.write(GUARD)
    refs.extend([worker, baseline, digest(Path(__file__)),
        digest(C / 'evidence/test-hol-completed-audit-failure-preservation-v1.py'),
        digest(C / 'HOL_COMPLETED_AUDIT_FAILURE_PRESERVATION_SOURCE_V1.md'),
        digest(OUT / 'exact-source-dispatch-guard.py.txt')])
    policy = {'rss_cap_bytes': 2 * 2**30, 'timeout_seconds': 180, 'reserve_bytes': 7 * 2**30,
              'sampling_seconds': 0.1, 'lock': LOCK}
    controls = save('extra-controls.json', {
        'schema': 'hol_completed_audit_failure_preservation_controls_v1',
        'extra_controls': {r['path']: r['sha256'] for r in refs}, 'destination': str(DEST), 'policy': policy,
        'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False})
    worker_command = [PYTHON, '-I', '-B', '-c', GUARD, str(WORKER), worker['sha256'], controls['sha256']]
    # Retained path/hash labels only; no original inventory member is opened here.
    inputs = {item['path']: item['sha256'] for item in inventory.values() if item['kind'] == 'file'}
    for ref in [*refs, controls, runner]:
        assert ref['path'] not in inputs or inputs[ref['path']] == ref['sha256']
        inputs[ref['path']] = ref['sha256']
    outputs = [str(DEST / n) for n in ('inventory-before.json', 'inventory-after.json',
               'whole-failed-audit-generation.tar.gz', 'archive-manifest.json')]
    command = [PYTHON, '-I', '-B', '-c', GUARD, str(RUNNER), runner['sha256'],
               '--cwd', str(ROOT), '--evidence', JOBS, '--timeout', '180', '--rss-gib', '2',
               '--reserve-gib', '7', '--lock', LOCK]
    for path in sorted(inputs): command.extend(['--input', path])
    for path in outputs: command.extend(['--output', path])
    command.extend(['--', *worker_command])
    assert sum(len(s.encode()) + 1 for s in command) < 1024**2
    recipe = save('launch-recipe.json', {
        'schema': 'hol_completed_audit_failure_preservation_inert_recipe_v1',
        'worker': worker, 'runner': runner, 'source_controls': controls,
        'python': {'path': PYTHON, 'sha256': PYTHON_SHA, 'historical_identity_requires_fresh_root_recheck': True},
        'worker_command_argv': worker_command, 'runner_command_argv': command,
        'exact_input_sha256': inputs, 'expected_output_paths': outputs,
        'job_evidence_root': JOBS, 'destination': str(DEST), 'policy': policy,
        'minimum_headroom_bytes': 9 * 2**30, 'minimum_free_disk_bytes': 2 * 2**30,
        'root_must_verify_fresh_exclusive_job_and_destination_paths': True,
        'root_must_verify_all231_plus_later_groups_and_all_known_control_PIDs_freshly': True,
        'root_must_bind_exact_recipe_worker_controls_runner_and_guard_before_launch': True,
        'root_must_collect_original_runner_terminal_and_review_complete_archive_evidence': True,
        'source_plan_and_historical_absence_are_not_current_scheduling_authority': True,
        'actual_root_activation': None, 'actual_fresh_absence': None, 'actual_resources': None,
        'ready': False, 'actual_job_started': False, 'execution_authorization': False,
        'usable_as_origin': False, 'proof_acceptance': False, 'full_port_complete': False})
    save('preparation-inputs.json', {
        'schema': 'hol_completed_audit_failure_preservation_source_inputs_v1',
        'files': {r['path']: {'bytes': r['bytes'], 'sha256': r['sha256']} for r in [*refs, runner]},
        'old819_inventory_not_modified': True, 'original_inventory_paths_dereferenced': False,
        'actual_preservation_job_started': False, 'proof_acceptance': False, 'full_port_complete': False})
    print(json.dumps({'worker': worker['sha256'], 'controls': controls['sha256'], 'recipe': recipe['sha256'],
        'runner_inputs': len(inputs), 'extra_controls': len(refs), 'actual_job_started': False, 'full_port_complete': False}))


if __name__ == '__main__': main()
