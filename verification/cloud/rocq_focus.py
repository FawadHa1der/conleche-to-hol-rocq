#!/usr/bin/env python3
"""One changed proof body against an intact incremental compiler origin.

For diagnosis only. Run through rocq_focus_exit.py. There is no reusable
marker, build identity or kernel mode. A successful edit must still be
submitted to the ordinary incremental driver with the entire selection.
"""
import argparse
import json
import os
from pathlib import Path
import re
import shutil

import rocq_dependencies
import rocq_incremental as inc
from rocq_incremental import CLOUD, FLAGS, fresh, need, sha, exclusive_json

NATIVE = Path('/workspace/.proof-native')
PREFIX = NATIVE / 'opam/conleche-linux'
EVIDENCE = CLOUD / 'evidence'
SUCCESS = 'command_passed_not_proof_accepted'


def location(path):
    need(path.parent == NATIVE and re.fullmatch('[a-z][a-z0-9-]*', path.name)
         and path.resolve() == path, 'expected direct Linux build directory')
    return path


def selection(result, plan, name):
    need(result['schema'] == 'rocq_incremental_linux_result_v1' and result['status'] == 'failed'
         and result['compile_only'] is True and result['recursive_kernel_checked'] is False
         and result['partial_certificate_issued'] is False and all(result[k] is False for k in FLAGS),
         'expected failed compile-only selection')
    groups = [result[k] for k in ('compiled_modules', 'reused_modules', 'failed_modules', 'blocked_modules')]
    known = set(groups[0]) | set(groups[1])
    need(name in groups[2] and groups[2][name] in result['commands']
         and set().union(*groups) == set(plan['order']) and sum(map(len, groups)) == len(plan['order'])
         and inc.closure(plan['modules'], [name]) - {name} <= known, 'incomplete imports or target')
    return known


def inventory(origin, successful):
    # -R searches recursively, so disallow unaccounted objects even in subdirectories.
    expected = {origin / (n + '.vo') for n in successful}
    found = set()
    for folder, dirs, files in os.walk(origin, onerror=raise_error):
        for item in dirs + files:
            path = Path(folder) / item
            need(not path.is_symlink(), 'aliased origin member')
            if path.suffix in {'.vo', '.vos', '.vio'}:
                need(path.is_file(), 'not a regular object')
                found.add(path)
    need(found == expected, 'unexpected or missing loadable object')
    return sorted(found)


def raise_error(error):
    raise error


def authenticate_failure(origins, origin, identity, result, name, row):
    """Bind the proposed retry to the actual failed command and its control inputs."""
    ref = result['failed_modules'][name]
    path = Path(ref['receipt'])
    need(path.name == 'receipt.json' and path.parent.parent == origin/'evidence'
         and path.resolve(strict=True) == path, 'wrong failed command path')
    receipt = origins.doc(path, ref['receipt_sha256'])
    inputs = [origin / (name + '.v'), *(origin / (k + '.vo') for k in row['imports'])]
    for file, expected in identity['helper_snapshots'].items():
        p = Path(file)
        need(p.parent == origin / 'controls', 'foreign snapshot')
        origins.hash(p, expected)
        inputs.append(p)
    inputs.extend(origin / k for k in ('identity.json', 'source-plan.json', 'source-pins.json'))
    fresh.verify_policy(receipt, inc.compile_policy(identity, name, row['sha256']))
    command = inc.compiler_command(PREFIX/'bin/coqc', name, identity)
    inc.verify_diagnostic(path.parent, receipt, command, origin, inputs, origin/(name+'.vo'),
                          identity['tool_sha256']['coqc'])
    for leaf, digest in receipt['evidence_files'].items():
        origins.hash(path.parent/leaf, digest)


def dependency_row(text, build, origin, name, imports):
    rows = []
    for line in text.replace(chr(92) + '\n', ' ').splitlines():
        if not line.strip():
            continue
        lhs, sep, rhs = line.partition(':')
        need(sep, 'bad coqdep line')
        outputs = [p for p in lhs.split() if p.endswith('.vo')]
        if not outputs:
            continue
        need(outputs == [name + '.vo'] and rhs.split()[:1] == [name + '.v'], 'unexpected target')
        local = []
        for item in rhs.split():
            if item.endswith('.vo'):
                p = (build / item).resolve(strict=True)
                if p.is_relative_to(PREFIX):
                    continue
                need(p.parent == origin, 'unplanned dependency path')
                local.append(p.stem)
        rows.append(sorted(local))
    need(rows == [sorted(imports)], 'authoritative dependency mismatch')


def run(origin, pin, name, build):
    need(re.fullmatch('[A-Za-z][A-Za-z0-9_]*', name) and re.fullmatch('[a-f0-9]{64}', pin),
         'bad module or pin')
    location(origin)
    location(build)
    need(not any(os.environ.get(k) for k in ('COQPATH', 'ROCQPATH', 'OCAMLPARAM', 'OCAMLRUNPARAM')),
         'unsupported ambient override')
    folder = EVIDENCE / build.name
    draft = folder / (name + '.v')
    need(draft.resolve(strict=True) == draft, 'aliased draft')
    digest = sha(draft)
    runtime = inc.runtime_paths(PREFIX)
    tools = {n: PREFIX/'bin'/n for n in ('coqc', 'coqdep', 'coqchk', 'ocamlc')}
    hashes = {k: sha(v) for k, v in tools.items()}
    libraries = fresh.libraries(PREFIX)
    need(libraries and all(Path(p).is_dir() for p in runtime.values()), 'missing toolchain')
    origins = inc.Origins([origin], hashes, libraries, runtime)
    identity, plan = origins.context(origin)
    result = origins.doc(origin / 'result.json', pin)
    need(identity['profile'] == 'agua' and identity['compile_only'] is True
         and identity['keep_going'] is True and identity['compiler_timing'] is True, 'wrong origin')
    pins = origins.doc(origin / 'source-pins.json', identity['source_pins_sha256'])
    order, entries, _ = inc.validate_plan(plan, pins)
    successful = selection(result, plan, name)
    row = entries[name]
    need(row['path'] == 'rocq/' + draft.name and digest != pins[name]
         and rocq_dependencies.imports(draft) == row['imports'], 'wrong source or changed imports')
    origins.hash(origin/draft.name, pins[name])
    authenticate_failure(origins, origin, identity, result, name, row)
    objects = inventory(origin, successful)
    for n in order:
        if n in successful:
            need(origins.module(origin, n) is not None, 'unverified dependency ' + n)
    controls = [origin/k for k in ('identity.json', 'result.json', 'source-plan.json', 'source-pins.json')]
    watched = {**inc.HELPERS, str(Path(__file__).resolve()): sha(__file__), str(draft): digest}
    build.mkdir()
    source = build / draft.name
    shutil.copyfile(draft, source)
    obj = source.with_suffix('.vo')
    snapshots = build/'controls'
    snapshots.mkdir()
    for file, expected in watched.items():
        if file == str(draft):
            continue
        snapshot = snapshots / Path(file).name
        shutil.copyfile(file, snapshot)
        need(sha(snapshot) == expected, 'changed helper')
        controls.append(snapshot)
    os.environ.update(runtime)
    os.environ['PATH'] = str(PREFIX / 'bin') + os.pathsep + os.environ.get('PATH', '')
    records = []

    def guard(produced=False, recheck=True):
        need(sha(source) == digest and all(sha(p) == h for p, h in watched.items()), 'input drift')
        need(inventory(origin, successful) == objects, 'changed imports')
        inventory(build, {name} if produced else set())
        if recheck:
            origins.recheck()

    guard()
    print('Verified', len(objects), 'objects and', len(origins.hashes), 'origin files', flush=True)
    for tool in ('coqdep', 'coqc'):
        compile_step = tool == 'coqc'
        policy = (inc.compile_policy(dict(identity, trial_seconds=45), name, digest) if compile_step
                  else fresh.runner_policy(120, inc.GIB))
        command = [str(tools[tool]), *(['-q', '-time'] if compile_step else []),
                   '-R', str(origin), 'ConLeche', '-R', '.', 'ConLeche', source.name]
        inputs = [source, *controls, *objects]
        outputs = [obj] if compile_step else []
        attempt, receipt = fresh.run_with_dependency_identity(
            fresh.DEPENDENCY_HELPER_SHA256, command, build, build/'evidence', inputs, outputs,
            policy['timeout_seconds'], policy['rss_cap_bytes'], policy['reserve_bytes'])
        ref = dict(receipt=str(attempt/'receipt.json'), receipt_sha256=sha(attempt/'receipt.json'))
        fresh.verify_policy(receipt, policy)
        if compile_step and receipt['status'] != SUCCESS:
            inc.verify_diagnostic(attempt, receipt, command, build, inputs, obj, hashes[tool])
        else:
            fresh.checked_receipt(ref, command, build, inputs, outputs, hashes[tool])
        # The command-specific receipt covers every object and control.
        # Check full provenance again at the end of the diagnostic.
        guard(compile_step and receipt['status'] == SUCCESS, recheck=compile_step)
        if not compile_step:
            dependency_row((attempt/'command.log').read_text(), build, origin, name, row['imports'])
        records.append(dict(tool=tool, status=receipt['status'], **ref))
        print(tool, receipt['status'], receipt['elapsed_seconds'], flush=True)
    need(fresh.libraries(PREFIX) == libraries, 'changed toolchain')
    exclusive_json(build/'focus.json', dict(schema='rocq_focus_v1', compile_only=True,
        origin=str(origin), origin_result_sha256=pin,
        module=name, source_sha256=digest, previous_source_sha256=pins[name], commands=records,
        verified_objects=len(objects), origin_files=len(origins.hashes), recursive_kernel_checked=False,
        partial_certificate_issued=False, **FLAGS))
    return int(records[-1]['status'] != SUCCESS)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--origin', type=Path, required=True)
    parser.add_argument('--pin', required=True)
    parser.add_argument('--name', required=True)
    parser.add_argument('--build', type=Path, required=True)
    raise SystemExit(run(**vars(parser.parse_args())))
