#!/usr/bin/env python3
"""Review and preserve isolated chained HOL trials. Never executes a proof job."""
import argparse
from collections import Counter
from functools import cache
import gzip
import hashlib
import io
import json
from pathlib import Path
import re
import shlex
import tarfile

ROOT = Path('/workspace')
NATIVE = ROOT / '.proof-native'
OPAM = NATIVE / 'opam/conleche-linux'
ENV = Path('/usr/bin/env')
OK = 'command_passed_not_proof_accepted'
FLAGS = dict(full_port_complete=False, proof_acceptance=False)
ARCHIVE = 'trials.tar.gz'


def check(ok, detail):
    if not ok:
        raise ValueError(str(detail))


def sha(data):
    return hashlib.sha256(data).hexdigest()


class Snapshot:
    """Read only recorded inputs and outputs, either live or from an in-memory archive."""
    def __init__(self, archive=None):
        self.archive = archive
        self.files = {}

    def data(self, path):
        name = str(path.relative_to(ROOT))
        check('..' not in path.parts and not path.is_relative_to(OPAM), path)
        check(path.is_relative_to(NATIVE) or path.is_relative_to(ROOT / 'conleche-to-hol-rocq'), path)
        if self.archive is None:
            check(path.resolve(strict=True) == path, path)
        if name not in self.files:
            self.files[name] = path.read_bytes() if self.archive is None else self.archive[name]
        return self.files[name]

    def read(self, path):
        return json.loads(self.data(path))

    @cache
    def digest(self, path):
        if path.is_relative_to(OPAM) or path == ENV:
            check('..' not in path.parts, path)
            return sha(path.read_bytes())
        return sha(self.data(path))

    def compare(self, path, expected):
        check(self.digest(path) == expected, f'hash mismatch {path}')


def command(files, line, build, runner, driver):
    status, directory = line.split()
    folder = Path(directory)
    check(folder.parent == build / 'evidence', directory)
    path = folder / 'receipt.json'
    r = files.read(path)
    check(r['status'] == status and r['cwd'] == str(build), path)
    check(all(r[k] is False for k in FLAGS), path)
    files.compare(runner, r['runner_sha256'])
    check(r['command'][:2] == [str(ENV), '-i'] and
          r['executable'] == dict(path=str(ENV), sha256=files.digest(ENV)), path)
    policy = r['policy']
    check((policy['timeout_seconds'], policy['rss_cap_bytes'], policy['reserve_bytes']) ==
          (120, 2**30, 7 * 2**30), path)
    request = files.read(folder / 'request.json')
    check(request == {k: r[k] for k in request} | dict(status='not_started', exit_code=None, failure=None), path)
    for key in ('command', 'inputs', 'runner_sha256', 'expected_outputs', 'policy', 'cwd'):
        check(key in request, path)
    check('request.json' in r['evidence_files'], path)
    if status in (OK, 'command_failed', 'resource_stopped'):
        check({'command.log', 'samples.jsonl', 'admission.json'} <= set(r['evidence_files']), path)
    for name, digest in r['evidence_files'].items():
        check(Path(name).name == name, name)
        files.compare(folder / name, digest)
    if status == OK:
        check(r['failure'] is None and r['exit_code'] == 0, path)
        check(set(r['expected_outputs']) == set(r['outputs']), path)
    else:
        check(status in ('command_failed', 'resource_stopped', 'runner_failed', 'admission_refused')
              and r['failure'] and not r.get('outputs'), path)
        if status == 'command_failed':
            check(r['exit_code'] not in (0, None), path)
    check(str(driver) in r['inputs'], driver)
    for name, digest in (r['inputs'] | r.get('outputs', {})).items():
        files.compare(Path(name), digest)
    info = {k: r[k] for k in ('started_utc', 'finished_utc', 'elapsed_seconds',
                              'status', 'exit_code', 'failure')}
    info.update(receipt=str(path), receipt_sha256=files.digest(path),
                log_sha256=r['evidence_files'].get('command.log'), verified_inputs=len(r['inputs']),
                verified_outputs=len(r.get('outputs', {})))
    return r, info


def review(files, evidence, tag):
    check(re.fullmatch(r'[A-Za-z0-9_-]+', tag), tag)
    log, launch, terminal = [evidence / (tag + suffix) for suffix in ('.log', '.launch.json', '.terminal.json')]
    start, end = files.read(launch), files.read(terminal)
    lines = files.data(log).decode().splitlines()
    check(len(lines) in (4, 5), log)
    build = Path(lines[1])
    trial, source = build / 'trial.json', build / 'diagnose.ml'
    t = files.read(trial)
    case, proofs = t['case'], t['proofs']
    check(build.parent == NATIVE / f'hol-chained-{case}-diagnostics', build)
    check(re.fullmatch(r'[A-Za-z0-9_-]+', case) and build.name.startswith('tmp'), build)
    check(t['trace'] is True and t['repair'] is True and all(t[k] is False for k in FLAGS), trial)
    check(t['targets'] and proofs[-len(t['targets']):] == t['targets'] and len(set(proofs)) == len(proofs), trial)
    check(start['tool'] == 'exec_command' and end['tool'] == 'write_stdin' and
          start['result']['session_id'] == end['arguments']['session_id'], terminal)
    args = shlex.split(start['arguments']['cmd'])
    work = Path(start['arguments'].get('workdir', ROOT / 'conleche-to-hol-rocq'))
    driver, = (work / a for a in args if a.endswith('.py'))
    check(driver.parent == NATIVE / 'dispatch-extra' and args[args.index('--case') + 1] == case
          and {'--repair', '--trace', '--execute'} <= set(args), launch)
    runner = work / 'verification/cloud/linux_job.py'
    compiled, head = command(files, lines[2], build, runner, driver)
    check(str(OPAM / 'bin/ocamlc') in compiled['command'] and
          compiled['command'][-4:] == ['hol_knot_arithmetic.ml', 'diagnose.ml', '-o', 'diagnose.byte'], launch)
    outputs = {str(build / (unit + ext)) for unit in ('diagnose', 'hol_knot_arithmetic')
               for ext in ('.cmi', '.cmo')} | {str(build / 'diagnose.byte')}
    check(set(compiled['expected_outputs']) == outputs and outputs.isdisjoint(compiled['inputs']), log)
    check(compiled['inputs'][str(source)] == t['trial_sha256'] == files.digest(source), source)
    for regex in (r'^let \(\) = print_endline "CHAINED_TRY (\w+)";;$', r'^let \(\) = chained_check "(\w+)"'):
        check(re.findall(regex, files.data(source).decode(), re.M) == proofs, source)
    commands, markers = [head], []
    if compiled['status'] == OK:
        runtime, tail = command(files, lines[3], build, runner, driver)
        commands.append(tail)
        bytecode = str(build / 'diagnose.byte')
        check(head['finished_utc'] <= tail['started_utc'] and bytecode in compiled['outputs'] and
              runtime['command'][-3:] == [str(OPAM / 'bin/ocamlrun'), '-b', bytecode], log)
        check(not runtime['expected_outputs'] and runtime['inputs'] == compiled['inputs'] | compiled['outputs'], log)
        if tail['log_sha256']:
            text = files.data(Path(tail['receipt']).with_name('command.log')).decode()
            markers = [s for s in text.splitlines() if s.startswith('CHAINED_')]
    passed = commands[-1]['status'] == OK
    expected = [f'CHAINED_{kind} {name}' for name in proofs for kind in ('TRY', 'OK')] + ['CHAINED_END']
    check(end['result']['exit_code'] == int(not passed), terminal)
    if passed:
        check(markers == expected and lines[-1] == 'Chained trial passed. Full knot replay remains required.', log)
    else:
        check(lines[-1] == commands[-1]['failure'] and len(lines) == len(commands) + 3 and
              markers == expected[:len(markers)] and markers != expected, log)
    # Keep partial compiler artifacts too, even where the failed command never certified them.
    members = build.rglob('*') if files.archive is None else (ROOT / n for n in files.archive)
    for p in members:
        if p.is_relative_to(build) and (files.archive is not None or p.is_file()):
            files.data(p)
    return dict(tag=tag, case=case, targets=t['targets'], planned=len(proofs), commands=commands,
                completed=sum(s.startswith('CHAINED_OK ') for s in markers),
                last_marker=markers[-1] if markers else None, trace_order_verified=True,
                hashes={str(p): files.digest(p) for p in (log, launch, terminal, trial, source, driver)})


def report(files, evidence, tags):
    check(tags, 'no trials')
    rows = [review(files, evidence, tag) for tag in tags]
    rows.sort(key=lambda row: row['commands'][0]['started_utc'])
    for a, b in zip(rows, rows[1:]):
        check(a['commands'][-1]['finished_utc'] <= b['commands'][0]['started_utc'], b['tag'])
    return dict(scope='Isolated HOL diagnostics only. Combined replay and registration audit pending.',
                evidence=str(evidence), trials=rows, archived_files=len(files.files),
                status=Counter(row['commands'][-1]['status'] for row in rows), **FLAGS)


def save(folder, files, data):
    folder.mkdir()
    dest = folder / ARCHIVE
    with gzip.GzipFile(filename=str(dest), mode='xb', mtime=0) as gz, tarfile.open(fileobj=gz, mode='w') as tar:
        for name, blob in sorted(files.files.items()):
            member = tarfile.TarInfo(name)
            member.size = len(blob)
            tar.addfile(member, io.BytesIO(blob))
    (folder / (ARCHIVE + '.sha256')).write_text(f'{sha(dest.read_bytes())}  {ARCHIVE}\n')
    (folder / 'review.json').write_text(json.dumps(data, sort_keys=True, indent=2) + '\n')
    (folder / Path(__file__).name).write_bytes(Path(__file__).read_bytes())


def verify(folder):
    archive = folder / ARCHIVE
    check((folder / (ARCHIVE + '.sha256')).read_text() == f'{sha(archive.read_bytes())}  {ARCHIVE}\n', archive)
    data = json.loads((folder / 'review.json').read_bytes())
    members = {}
    with tarfile.open(archive, mode='r:gz') as tar:
        for item in tar:
            check(item.isfile() and item.name not in members, item.name)
            members[item.name] = tar.extractfile(item).read()
    files = Snapshot(members)
    check(report(files, Path(data['evidence']), [row['tag'] for row in data['trials']]) == data and
          files.files == members, 'archive review differs')
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('evidence', nargs='?', type=Path, help='directory containing TAG.launch.json files')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--save', type=Path, help='new output directory, never overwritten')
    mode.add_argument('--verify', type=Path, help='recheck a saved directory, including external runtime hashes')
    args = parser.parse_args()
    if args.verify:
        result = verify(args.verify)
    elif args.evidence:
        directory = args.evidence.resolve(strict=True)
        files = Snapshot()
        tags = {p.name.removesuffix('.launch.json') for p in directory.glob('*.launch.json')}
        check(tags == {p.name.removesuffix('.terminal.json') for p in directory.glob('*.terminal.json')},
              'incomplete launch/terminal pairs')
        result = report(files, directory, tags)
        if args.save:
            save(args.save, files, result)
            check(verify(args.save) == result, 'archive round trip failed')
    else:
        parser.error('supply an evidence directory or --verify')
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
