"""Recheck the eleven Dec 15 isolated HOL runs, including seven failed attempts.

Run with the recovered core, toolchain, knot-v2, trial and selection files
under /workspace/.proof-native (or supply an alternate root). No proof jobs.
"""
from collections import Counter
from functools import cache
import hashlib
import json
from pathlib import Path
import re
import sys

NATIVE = Path('/workspace/.proof-native')
ROOT = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else NATIVE
REC = ROOT / 'recovery'
CLOUD = REC / 'selection/verification/cloud'
VERSIONS = dict(application=1, binder=1, cached=1, app2=2, binder2=2, cached2=2,
                binder3=3, cached3=4, cached4=5, binder4=6, cached5=7)
OK = 'command_passed_not_proof_accepted'
FLAGS = dict(full_port_complete=False, proof_acceptance=False)


def need(condition, detail):
    if not condition:
        raise ValueError(str(detail))


@cache
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def local(name):
    rel = Path(name).relative_to(NATIVE)
    need('..' not in rel.parts, name)
    return ROOT / rel


def receipt(line, build, driver):
    status, directory = line.split()
    evidence = local(directory)
    need(evidence.parent == build / 'evidence', directory)
    path = evidence / 'receipt.json'
    r = read(path)
    need(r['status'] == status and local(r['cwd']) == build, path)
    need(all(r[k] is False for k in FLAGS), path)
    need(r['runner_sha256'] == sha(CLOUD / 'linux_job.py'), path)
    need(r['command'][:2] == ['/usr/bin/env', '-i'] and
         r['executable'] == dict(path='/usr/bin/env', sha256=sha(Path('/usr/bin/env'))), path)
    need(set(r['evidence_files']) == {p.name for p in evidence.iterdir()} - {'receipt.json'}, path)
    for name, digest in r['evidence_files'].items():
        need(sha(evidence / name) == digest, evidence / name)
    request = read(evidence / 'request.json')
    need(request == {k: r[k] for k in request} | dict(status='not_started', exit_code=None, failure=None), path)
    need(set(r['expected_outputs']) == set(r.get('outputs', {})), path)
    files = {local(k): v for k, v in (r['inputs'] | r.get('outputs', {})).items()}
    # This path was shared by all seven driver versions. Verify the immutable snapshot.
    need(files.pop(CLOUD / 'diagnose_hol_chained.py') == sha(driver), driver)
    for file, digest in files.items():
        need(sha(file) == digest, file)
    summary = {k: r[k] for k in ('started_utc', 'finished_utc', 'elapsed_seconds',
                                  'status', 'exit_code', 'failure')}
    summary.update(receipt=str(path.relative_to(ROOT)), receipt_sha256=sha(path),
                   log_sha256=sha(evidence / 'command.log'), verified_inputs=len(r['inputs']),
                   verified_outputs=len(r['expected_outputs']))
    return r, summary


def review(tag, version):
    log = REC / f'hol-trial-{tag}.log'
    launch, terminal = log.with_suffix('.launch.json'), log.with_suffix('.terminal.json')
    first, last = read(launch), read(terminal)
    lines = log.read_text().splitlines()
    build = local(lines[1])
    trial = build / 'trial.json'
    t = read(trial)
    case = t['case']
    need(case == ('application' if tag == 'app2' else tag.rstrip('2345')), tag)
    need(build.parent == ROOT / f'hol-chained-{case}-diagnostics', tag)
    need(first['result']['session_id'] == last['arguments']['session_id'] and
         local(first['arguments']['workdir']) == REC / 'selection' and
         f'--case {case} --trace --repair' in first['arguments']['cmd'], tag)
    need(t['trace'] is True and t['repair'] is True and all(t[k] is False for k in FLAGS), trial)
    driver = REC / f'diagnose-v{version}.py'
    compiler, compile_info = receipt(lines[2], build, driver)
    runtime, run_info = receipt(lines[3], build, driver)
    source = build / 'diagnose.ml'
    need(compiler['status'] == OK and compiler['exit_code'] == 0 and
         compiler['command'][-3:] == ['diagnose.ml', '-o', 'diagnose.byte'], tag)
    need(compiler['inputs'][lines[1] + '/diagnose.ml'] == t['trial_sha256'] == sha(source), tag)
    need(compiler['outputs'].keys().isdisjoint(compiler['inputs']) and
         runtime['inputs'] == compiler['inputs'] | compiler['outputs'] and
         runtime['command'][-1] == lines[1] + '/diagnose.byte' in compiler['outputs'], tag)
    need(compiler['finished_utc'] <= runtime['started_utc'], tag)
    proofs = t['proofs']
    need(proofs[-len(t['targets']):] == t['targets'] and len(set(proofs)) == len(proofs), trial)
    for pattern in (r'^let \(\) = print_endline "CHAINED_TRY (\w+)";;$', r'^let \(\) = chained_check "(\w+)"'):
        need(re.findall(pattern, source.read_text(), re.M) == proofs, source)
    command_log = (ROOT / run_info['receipt']).with_name('command.log')
    markers = [s for s in command_log.read_text().splitlines() if s.startswith('CHAINED_')]
    expected = [f'CHAINED_{kind} {name}' for name in proofs for kind in ('TRY', 'OK')] + ['CHAINED_END']
    passed = runtime['status'] == OK
    need(last['result']['exit_code'] == int(not passed), terminal)
    if passed:
        need(markers == expected and runtime['exit_code'] == 0 and runtime['failure'] is None, tag)
    else:
        need(runtime['status'] in ('resource_stopped', 'command_failed') and runtime['exit_code'] and
             lines[4] == runtime['failure'] and markers == expected[:len(markers)] and
             markers[-1].startswith('CHAINED_TRY '), tag)
    return dict(tag=tag, case=case, driver_version=version, targets=t['targets'], planned=len(proofs),
                completed=sum(s.startswith('CHAINED_OK ') for s in markers), last_marker=markers[-1],
                trace_order_verified=True, compiler=compile_info, runtime=run_info,
                hashes={str(p.relative_to(ROOT)): sha(p) for p in (log, launch, terminal, trial, source, driver)})


if __name__ == '__main__':
    trials = [review(tag, version) for tag, version in VERSIONS.items()]
    for prev, following in zip(trials, trials[1:]):
        need(prev['runtime']['finished_utc'] <= following['compiler']['started_utc'], following['tag'])
    json.dump(dict(scope='Isolated chained HOL diagnostics only. Integrated replay remains required.',
                   trials=trials, runtime_status=Counter(t['runtime']['status'] for t in trials),
                   **FLAGS), sys.stdout, sort_keys=True, indent=2)
    print()
