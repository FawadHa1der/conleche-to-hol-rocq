"""Read-only Main contention audit. From repo root use python3.12 -B .../review.py --start or --finish.

The Main checker runs -silent. Its exact recursive roots and the two coqdep reports
establish the selected closure. There is no per-library execution trace.
"""
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path('verification/cloud').resolve(strict=True)))
import driver_exit
import rocq_joint_review as joint
import rocq_trailing_queries as queries
from rocq_dependencies import uncomment
from rocq_incremental import CLOUD, GIB, closure_digest, fresh, need, policies, sha, validate_plan
from rocq_joint_review import BASE, EVIDENCE, FLAGS, PREFIX, complete, provisional, read
from rocq_plan_delta import digest, encode, unpack

PREVIOUS = EVIDENCE / 'main-stop-acquired-v4'
ORIGIN = BASE / 'main-stop-contention-v1'
SAVED = EVIDENCE / ORIGIN.name
BUILD = BASE / 'main-stop-contention-kernel-v1'
FOLDER = EVIDENCE / BUILD.name
PYTHON = '/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
INPUT = 'verification/cloud/evidence/' + BUILD.name + '/inputs/'
ARGV = [PYTHON, '-B', '-u', 'verification/cloud/rocq_incremental.py',
        '--plan', INPUT + 'plan.json', '--source-pins', INPUT + 'pins.json', '--prefix', str(PREFIX),
        '--profile', 'main', '--origin', str(ORIGIN), '--build', str(BUILD)]
IDENTITY = 'a0c51a75864d650a5d144a83d635d9d23ee7997cd32a5418084016becea60ef8'
MARKERS = 'bb535dc27fc2feaf6b15dace475d57f0a95a3c3c33eb6938ed136c69d4e0f88d'
INPUTS = '25d0c4b74ef206e507b54612c865d6a280da192d2e9b7bc678b9d1bf747149c4'
# All 19,848 hashes expected from Origins, including direct compiler inputs and logs.
LINEAGE = 'f6f2a5176276ff0b1a27b00e75ede15bfa4902d118ba310706e2c8b221666348'
SUMMARY = '263ae57ce30ab0954cf7211712e543a9280fe82738ec570e04d44859c5405ad3'
NEW = ['SourceParallelWorkerStop' + n for n in ('Ticks', 'CountRelease', 'Contention', 'Pop')]
EVIDENCE_FILES = {'admission.json', 'command.log', 'final-memory.json', 'request.json', 'samples.jsonl'}


def selection():
    helpers = ('rocq_joint_review.py', 'driver_exit.py', 'rocq_plan_delta.py',
               'rocq_trailing_queries.py', 'rocq_group_report.py')
    need(digest(encode({n: sha(CLOUD / n) for n in helpers})) ==
         'fe55f1fd060499782e1e8f5fffd41943df6996053a1f5fe7df8803f2a570c892', 'review helpers')
    # This compile predated the Agua EQ profile. Retain its own driver identity.
    saved = ('comparison.json', 'closed-queries.json', 'check-origins.log', 'driver-exit.json',
             'driver-start.json', 'launch-tool-return.json', 'terminal-tool-return.json', 'delta.json', 'driver.log')
    need(digest(encode({n: sha(SAVED / n) for n in saved})) ==
         '361d99df631d15c3f508f77ae914e9d504810f295d6bbce5c547bf197a555bc9', 'compiler evidence')
    base = (PREVIOUS / 'plan.json').read_bytes()
    prior, change, comparison = json.loads(base), read(SAVED / 'delta.json'), read(SAVED / 'comparison.json')
    data, pins = unpack(base, change)
    plan = json.loads(data)
    order, entries, targets = validate_plan(plan, json.loads(pins))
    need(targets == prior['targets'] + NEW[-1:] == comparison['targets'] and len(targets) == 28
         and len(order) == 1747 and set(change['changed']) == set(NEW)
         and all(entries[k] == v for k, v in prior['modules'].items())
         and sum(len(v['imports']) for v in entries.values()) == 20237
         and closure_digest(entries, targets) == '8b972e71bde590e8e07a8bea99e299100a849d41dcb71ffee8d7b319bf0c30c9',
         'Main closure')
    identity, result, review = read(ORIGIN / 'identity.json'), read(ORIGIN / 'result.json'), read(SAVED / 'check-origins.log')
    end = read(SAVED / 'driver-exit.json')
    provisional(identity, review, end)
    complete(result, True, order)
    need(sha(ORIGIN / 'identity.json') == IDENTITY and identity['profile'] == 'main'
         and identity['plan_sha256'] == sha(ORIGIN / 'source-plan.json') == digest(data)
         and identity['source_pins_sha256'] == sha(ORIGIN / 'source-pins.json') == digest(pins)
         and end['exit_code'] == end['wait_status'] == 0 and end['signal'] is None
         and end['result_sha256'] == sha(ORIGIN / 'result.json') and result['compiled_modules'] == NEW
         and review['origins'] == [dict(origin=str(ORIGIN), copied_original_compiles=1743,
             missing_success_markers=0, plan_modules=1747, verified_successful_compiles=1747)], 'compiler result')
    texts = [uncomment(Path(entries[n]['path']).read_text()) for n in NEW]
    need(sum(s.count('Qed.') for s in texts) == comparison['proof_blocks'] == 22
         and all(s.count('Proof.') == s.count('Qed.') == len(re.findall(r'^(?:Lemma|Theorem) \w+', s, re.M))
                 for s in texts), 'proof blocks')
    groups = [[q] for q in comparison['queries']]
    need(len(groups) == 5 and queries.review(ORIGIN.name, NEW[-1], entries[NEW[-1]]['sha256'], groups)
         == read(SAVED / 'closed-queries.json'), 'terminal assumption checks')
    controls = joint.controls_for(BUILD, 'main', dict(plan_sha256=digest(data), source_pins_sha256=digest(pins),
        origins=[dict(name=ORIGIN.name, identity=IDENTITY)]), {k: identity[k] for k in joint.TOOLCHAIN})
    return order, entries, targets, controls, identity


def compiler_inputs(order, entries, controls):
    files, hashes, objects = dict(controls), {}, {}
    for name in order:
        entry = entries[name]
        path = ORIGIN / 'compiled' / (name + '.json')
        raw = path.read_bytes()
        hashes[name] = digest(raw)
        marker = json.loads(raw)
        provisional(marker)
        dependencies = {k: dict(object_sha256=objects[k]) for k in entry['imports']}
        need(marker['module'] == name and marker['dependencies'] == dependencies
             and marker['source_sha256'] == entry['sha256'] == sha(driver_exit.ROOT / entry['path'])
             and marker['kind'] == ('compiled' if name in NEW else 'reused_successful_linux_compile'), name)
        obj = objects[name] = marker['object_sha256']
        ref = marker.get('original_compile_receipt', marker)
        need(sha(Path(ref['receipt'])) == ref['receipt_sha256'], 'original compiler receipt ' + name)
        expected = dict(module=name, kind='reused_successful_linux_compile', dependencies=dependencies,
            source_sha256=entry['sha256'], object_sha256=obj, origin_marker=dict(path=str(path), sha256=hashes[name]),
            original_compile_receipt={k: ref[k] for k in ('receipt', 'receipt_sha256')}, **FLAGS)
        child = read(BUILD / 'compiled' / path.name)
        provisional(child)
        need(child == expected, 'compiler lineage ' + name)
        files[str(BUILD / (name + '.v'))] = entry['sha256']
        files[str(BUILD / (name + '.vo'))] = obj
    need(digest(encode(hashes)) == MARKERS and len(files) == 3502 and digest(encode(files)) == INPUTS,
         'reviewed compiler markers or kernel input manifest')
    return files


def admission(memory):
    need(memory['cgroups'], 'missing memory hierarchy')
    available = memory['host_available_bytes']
    for row in memory['cgroups']:
        for key in ('memory.high', 'memory.max'):
            limit = row['limits_bytes'][key]
            if limit is not None:
                available = min(available, max(0, limit - row['usage_bytes']))
    need(memory['effective_headroom_bytes'] == available, 'recorded headroom')
    return available


def request_check(request, targets, controls, identity, memory):
    checker = PREFIX / 'bin/coqchk'
    provisional(request)
    need(policies('main') == fresh.runner_policy(3600, 16 * GIB), 'Main policy')
    fresh.verify_policy(request, policies('main'))
    need(request['status'] == 'not_started' and request['exit_code'] is None and request['failure'] is None
         and request['expected_outputs'] == [] and request['cwd'] == str(BUILD)
         and request['command'] == [str(checker), '-silent', '-o', '-R', '.', 'ConLeche'] +
         ['ConLeche.' + k for k in targets], 'recursive Main request')
    need(request['executable'] == dict(path=str(checker), sha256=sha(checker))
         and request['executable']['sha256'] == identity['tool_sha256']['coqchk']
         and request['runner_sha256'] == controls[str(BUILD / 'controls/linux_job.py')], 'checker or runner')
    need(admission(memory) >= 23 * GIB, 'admission')


def samples(lines, memory, receipt, pid):
    need(sha(joint.CLOSED) == joint.CLOSED_SHA, 'process identity helper')
    sys.path.insert(0, str(joint.CLOSED.parent))
    from closed_run import process_identity
    leader = process_identity(receipt['leader'])
    need(leader[0] == leader[2] and leader[1] == pid, 'driver and kernel group')
    minimum, elapsed, peak, count = admission(memory), 0, 0, 0
    for count, line in enumerate(lines, 1):
        sample = json.loads(line)
        need([process_identity(r) for r in sample['members']] == [leader]
             and sample['elapsed_seconds'] > elapsed, 'sample order or identity')
        elapsed = sample['elapsed_seconds']
        peak = max(peak, sample['members'][0]['rss_bytes'])
        minimum = min(minimum, admission(sample['memory']))
    need(count and elapsed <= receipt['elapsed_seconds'] <= 3600
         and peak == receipt['sampled_peak_group_rss_bytes'] <= 16 * GIB
         and minimum == receipt['minimum_headroom_bytes'] >= 7 * GIB, 'sampled resource limits')
    return count, peak, minimum


def summary(log, result):
    categories = fresh.kernel_summary(log.decode())
    need(digest(log) == SUMMARY and categories == result['assumption_categories'], 'silent kernel summary')
    return categories


def preflight(order, entries, controls, identity, pid):
    sources = [BUILD / (n + '.v') for n in order]
    options = ['-R', '.', 'ConLeche'] + [s.name for s in sources]
    jobs = [('coqc', ['--version']), ('ocamlc', ['-version']), ('coqc', ['-where']),
            ('coqdep', ['-sort'] + options), ('coqdep', options)]
    paths = list((BUILD / 'evidence').glob('*/request.json'))
    attempts = {tuple(read(p)['command']): p.parent for p in paths}
    need(len(paths) == len(attempts) == 6, 'expected five preflights and one kernel')
    refs, logs = [], []
    for i, (name, args) in enumerate(jobs):
        tool = PREFIX / 'bin' / name
        command = [str(tool)] + args
        path = attempts.pop(tuple(command)) / 'receipt.json'
        receipt = read(path)
        ref = dict(receipt=str(path), receipt_sha256=sha(path))
        provisional(receipt)
        fresh.verify_policy(receipt, fresh.runner_policy(30 if i < 3 else 120, GIB))
        tool_hash = identity['tool_sha256'][name]
        need(sha(tool) == tool_hash and receipt['leader']['ppid'] == pid and
             set(receipt['evidence_files']) == EVIDENCE_FILES, 'preflight tool, parent or evidence')
        expected = list(map(Path, controls)) + (sources if i >= 3 else [])
        folder = fresh.checked_receipt(ref, command, BUILD, expected, [], tool_hash)
        refs.append(ref)
        logs.append((folder / 'command.log').read_text())
    need(re.search(r'version 9\.2(?:\.0)?(?:\s|$).*OCaml 5\.4\.1', logs[0], re.S)
         and re.fullmatch(r'5\.4\.1\s*', logs[1]) and logs[2].strip() == identity['runtime']['ROCQLIB'],
         'versions or library')
    names = logs[3].split()
    need(all(re.fullmatch(r'(?:\./)?[A-Za-z][A-Za-z0-9_]*\.v', name) for name in names), 'coqdep names')
    ordered = [Path(name).stem for name in names]
    fresh.validate_order(ordered, entries, order)
    links = fresh.dependency_adjacency(logs[4], entries, BUILD, PREFIX)
    need(read(BUILD / 'coqdep.json') == dict(order=ordered, **refs[3])
         and links == {n: row['imports'] for n, row in entries.items()}
         and read(BUILD / 'dependency-adjacency.json') == dict(imports=links, **refs[4]), 'coqdep reports')
    return refs, ordered, next(iter(attempts.values()))


def review(phase):
    need(phase in ('--start', '--finish'), 'phase')
    order, entries, targets, controls, identity = selection()
    folder, result_file, expected = driver_exit.request(ARGV)
    launch, start = read(folder / 'launch-tool-return.json'), read(folder / 'driver-start.json')
    provisional(start)
    need(folder == FOLDER and result_file == BUILD / 'result.json' and launch['tool'] == 'exec_command'
         and launch['arguments']['cmd'] == joint.launch_command(ARGV)
         and launch['arguments']['workdir'] == str(driver_exit.ROOT)
         and type(launch['result']['session_id']) is int and launch['result']['session_id'] > 0
         and 'exit_code' not in launch['result'] and start['kind'] == 'linux-driver-start'
         and all(start[k] == v for k, v in expected.items())
         and start['driver_sha256'] == controls[str(BUILD / 'controls/rocq_incremental.py')], 'driver start')
    files = compiler_inputs(order, entries, controls)
    refs, ordered, attempt = preflight(order, entries, controls, identity, start['driver_pid'])
    request, memory = read(attempt / 'request.json'), read(attempt / 'admission.json')
    request_check(request, targets, controls, identity, memory)
    need(all(Path(p).resolve(strict=True) == Path(p) for p in files), 'aliased input')
    joint.check_inputs(files, controls, order, request)
    print('Rechecked 1747 original compiler receipt hashes, 22 proof blocks and 5 closed assumption queries in the compiler origin.')
    print('Verified 5 preflight commands, 28 ordered recursive targets, 1747 modules and 20237 imports.')
    print('All 3502 actual inputs verified. Request SHA256', sha(attempt / 'request.json'))
    if phase == '--start':
        print('Inputs only. No kernel result. proof_acceptance=false full_port_complete=false')
        return
    driver, result = driver_exit.verify(ARGV), read(result_file)
    complete(result, False, order)
    need(driver['wait_status'] == driver['exit_code'] == 0 and driver['signal'] is None
         and result['compiled_modules'] == [] and result['reused_modules'] == ordered, 'driver exit or reuse')
    need(digest(encode(result['origin_metadata_and_artifact_hashes'])) == LINEAGE, 'compiler manifest')
    ref = dict(receipt=str(attempt / 'receipt.json'), receipt_sha256=sha(attempt / 'receipt.json'))
    need(result['commands'] == refs + [ref] and result['kernel_receipt'] == ref, 'result commands')
    need(fresh.checked_receipt(ref, request['command'], BUILD, map(Path, files), [],
         identity['tool_sha256']['coqchk']) == attempt, 'kernel receipt')
    receipt = read(attempt / 'receipt.json')
    provisional(receipt)
    need(set(receipt['evidence_files']) == EVIDENCE_FILES
         and all(receipt[k] == v for k, v in request.items() if k not in ('status', 'exit_code')),
         'changed request or kernel evidence')
    last = json.loads((FOLDER / 'driver.log').read_text().splitlines()[-1])
    need(last == dict(status=result['status'], compiled=0, reused=len(ordered),
                      recursive_kernel_checked=True, **FLAGS), 'terminal driver summary')
    with (attempt / 'samples.jsonl').open('rb') as stream:
        count, peak, minimum = samples(stream, memory, receipt, driver['driver_pid'])
    categories = summary((attempt / 'command.log').read_bytes(), result)
    print('Driver waitpid 0. Terminal tool response present', (FOLDER / 'terminal-tool-return.json').exists())
    print(count, 'samples, peak RSS', peak, 'bytes, minimum headroom', minimum, 'bytes')
    print('Kernel seconds', receipt['elapsed_seconds'], 'receipt SHA256', ref['receipt_sha256'])
    print('Kernel result SHA256', driver['result_sha256'])
    print('Recursive -silent -o context summary', categories)
    print('proof_acceptance=false full_port_complete=false')


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    review(sys.argv[1])
