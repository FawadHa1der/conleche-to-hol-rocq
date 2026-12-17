"""Review a pinned joint worker audit. No writes or proof tools.

Run at the repository root. The first origin is agua-worker-call-audit-v1.
  --preview NAME...            print source-only proposal for ordered extra origins
  --delta NAME...              print canonical joint delta for planner comparison
  --pin BUILD PROFILE NAME...  after registering profile, print proposed origins.json
  --origins|--start|--finish BUILD SHA256  check using reviewed origins.json digest
Only --finish checks a completed recursive run. No phase accepts correspondence.
"""
from collections import Counter
from dataclasses import dataclass
import importlib.util
import json
from pathlib import Path
import re
import shlex
import sys

import driver_exit
import rocq_incremental as inc
from rocq_incremental import need, sha
from rocq_plan_delta import digest, encode, pack, unpack

EVIDENCE = inc.CLOUD / 'evidence'
BASE = Path('/workspace/.proof-native')
PREFIX = BASE / 'opam/conleche-linux'
FIRST = 'agua-worker-call-audit-v1'
FIRST_DELTA = 'a266f313709d2fd9df45521e681f92ce11e0659ee6607a10b23b6e6163a0a2f0'
FIRST_ID = '585f7c4cf7e0e8b4c416f14d97cc00b1607cd46349a6a3a00b09b49a42dd4abe'
FIRST_EXIT = 'ceb6dadc39587496bc1d912e8f3cea5287392d9da3169f469565eaad37e38942'
CLOSED = EVIDENCE / 'agua-worker-copy-selection-v1/closed_run.py'
CLOSED_SHA = '0805ef99900492ce2570415b717cf3c9910867faf89d676528d39436635672de'
HELPERS = ('rocq_incremental.py', 'rocq_fresh_v2.py', 'rocq_dependencies.py',
           'linux_job.py', 'rocq_timeout.py')
TOOLCHAIN = ('tool_sha256', 'library_sha256', 'runtime')
FLAGS = {'proof_acceptance': False, 'full_port_complete': False}


def read(path):
    return json.loads(path.read_bytes())


def valid_name(name):
    need(re.fullmatch('[a-z][a-z0-9-]*', name), 'invalid build name')
    return name


def provisional(*docs):
    need(all(doc[k] is False for doc in docs for k in FLAGS), 'flags')


def shared_plan():
    data = (EVIDENCE / 'agua-elf-request-rows-v1/plan.json').read_bytes()
    via = (EVIDENCE / 'agua-output-report-v1/delta.json').read_bytes()
    need(digest(via) == '5a54cf249d839a99958f0d35098d36e55241fb9f0fe7d6b2ca0140c0f09ddd10',
         'shared source delta')
    return unpack(data, json.loads(via))[0]


@dataclass
class Selection:
    plan: dict
    delta: bytes
    owners: dict
    info: dict


def merge(plan, owners, name, old):
    # unpack has checked topological order, exact closure, target uniqueness and pins.
    for module in old['order']:
        row = old['modules'][module]
        if module in owners:
            need(plan['modules'][module] == row, 'origin source, path or imports differ: ' + module)
        else:
            owners[module] = name
            plan['order'].append(module)
            plan['modules'][module] = row
    plan['targets'].extend(old['targets'])


def project(names):
    """Materialize a lossless ordered union. No live builds or success assumptions."""
    need(names and len(set(names)) == len(names), 'empty or duplicate origins')
    shared = shared_plan()
    plan = dict(json.loads(shared), order=[], modules={}, targets=[])
    owners, origins = {}, []
    for name in names:
        data = (EVIDENCE / valid_name(name) / 'delta.json').read_bytes()
        change = json.loads(data)
        raw, pins = unpack(shared, change)
        old = json.loads(raw)
        if name == FIRST:
            need(digest(data) == FIRST_DELTA, 'worker-call source delta')
            inc.validate_profile('agua-worker-call', old['modules'], old['targets'])
        merge(plan, owners, name, old)
        origins.append(dict(name=name, delta=digest(data), modules=len(old['order']),
                            targets=old['targets'], plan_sha256=digest(raw),
                            source_pins_sha256=digest(pins)))
    entries, targets = plan['modules'], plan['targets']
    plan['module_count'] = len(entries)
    pins = {m: row['sha256'] for m, row in entries.items()}
    inc.validate_plan(plan, pins)
    change = pack(shared, encode(plan), encode(pins))
    delta = encode(change)
    counts = Counter(owners.values())
    info = dict(origins=origins, assignment=[counts[n] for n in names],
                assignment_sha256=digest(encode(owners)), delta=digest(delta),
                plan_sha256=change['plan_sha256'], source_pins_sha256=change['pins_sha256'],
                closure_sha256=inc.closure_digest(entries, targets),
                imports=sum(len(e['imports']) for e in entries.values()),
                targets=len(targets), modules=len(entries), kernel_inputs=2 * len(entries) + 8, **FLAGS)
    return Selection(plan, delta, owners, info)


def registered(profile, selection):
    plan = selection.plan
    entries, targets = plan['modules'], plan['targets']
    need(profile in inc.joint_profiles() and profile in inc.TRACED_PROFILES, 'unregistered joint profile')
    inc.validate_profile(profile, entries, targets)
    previous = read(EVIDENCE / 'agua-pending-verdict-v10/plan.json')['modules']
    need(set(previous) == inc.closure(entries, inc.VERDICT_TARGETS)
         and all(previous[k] == entries[k] for k in previous), 'verdict inputs')
    need(len(inc.closure(entries, inc.RETURN_TARGETS)) == 2062 and
         inc.closure_digest(entries, inc.RETURN_TARGETS) == inc.RETURN_CLOSURE_SHA256, 'return inputs')
    need(inc.elf_closure_digest(entries) == inc.ELF_CLOSURE_SHA256, 'checker inputs')
    kernel = inc.fresh.runner_policy(21600, 14 * inc.GIB)
    need(inc.policies(profile) == kernel and kernel['reserve_bytes'] == 7 * inc.GIB
         and kernel['sampling_seconds'] == 0.1, 'kernel limits')


def extended(extra):
    need(extra, 'missing additional origins')
    selection = project([FIRST, *extra])
    targets = selection.plan['targets']
    need(tuple(targets[:len(inc.WORKER_CALL_TARGETS)]) == inc.WORKER_CALL_TARGETS, 'worker-call prefix')
    return selection


def argv_for(name, profile, origins, compile_flags=()):
    inputs = 'verification/cloud/evidence/' + name + '/inputs/'
    args = [sys.executable, '-B', '-u', 'verification/cloud/rocq_incremental.py',
            '--plan', inputs + 'plan.json', '--source-pins', inputs + 'pins.json',
            '--prefix', str(PREFIX), '--profile', profile]
    for folder in ('linux-generated', 'checker-byte-groups-v1', 'checker-link-segments-v3'):
        args.extend(['--source-root', str(BASE / folder)])
    args.extend(compile_flags)
    for origin in origins:
        args.extend(['--origin', str(origin)])
    return args + ['--build', str(BASE / name)]


def launch_command(argv):
    return 'exec ' + shlex.join(argv[:3] + [driver_exit.MONITOR] + argv[3:])


def complete(result, compile_only, modules):
    provisional(result)
    status = ('compiled_diagnostic_not_kernel_checked' if compile_only
              else 'recursive_kernel_checked_not_correspondence_accepted')
    need(result['schema'] == 'rocq_incremental_linux_result_v1' and result['status'] == status
         and result['compile_only'] is compile_only and result['recursive_kernel_checked'] is (not compile_only)
         and result['partial_certificate_issued'] is False and result['failed_modules'] == {}
         and result['blocked_modules'] == {} and not result.get('failure')
         and sorted(result['reused_modules'] + result['compiled_modules']) == sorted(modules),
         'unsuccessful or incomplete origin')


def compiler_pin(row):
    """Bind a past driver to its own launch and staged bytes, never to the new driver."""
    name = row['name']
    saved, origin = EVIDENCE / name, BASE / name
    mode = name != FIRST
    profile = 'agua' if mode else 'agua-worker-call'
    docs, hashes = {}, {}
    for key, path in {'identity': origin / 'identity.json', 'result': origin / 'result.json',
                      'start': saved / 'driver-start.json', 'exit': saved / 'driver-exit.json',
                      'review': saved / 'check-origins.log'}.items():
        raw = path.read_bytes()
        hashes[key] = digest(raw)
        docs[key] = json.loads(raw)
    provisional(*docs.values())
    meta, start, end = docs['identity'], docs['start'], docs['exit']
    if not mode:
        need(hashes['identity'] == FIRST_ID and hashes['exit'] == FIRST_EXIT, 'worker-call pin')
    need(meta['profile'] == profile and meta['compile_only'] is mode
         and meta['driver_sha256'] == meta['helpers'][str(inc.CLOUD / HELPERS[0])] == start['driver_sha256']
         and meta['driver_sha256'] == sha(origin / 'controls' / HELPERS[0]), 'origin identity or driver')
    pins = (origin / 'source-pins.json').read_bytes()
    need(row['plan_sha256'] == meta['plan_sha256'] == sha(origin / 'source-plan.json')
         and row['source_pins_sha256'] == meta['source_pins_sha256'] == digest(pins), 'origin plan or pins')
    flags = ['--compile-only'] if mode else []
    if meta['keep_going']:
        flags.append('--keep-going')
    if 'trial_seconds' in meta:
        flags.append('--short-trials')
    argv = argv_for(name, profile, [o['path'] for o in meta['origins']], flags)
    launch = read(saved / 'launch-tool-return.json')
    need(start['kind'] == 'linux-driver-start' and start['argv'] == argv
         and start['cwd'] == launch['arguments']['workdir'] == str(driver_exit.ROOT)
         and start['monitor_sha256'] == sha(inc.CLOUD / 'driver_exit.py')
         and launch['tool'] == 'exec_command' and launch['arguments']['cmd'] == launch_command(argv)
         and end['kind'] == 'linux-driver-waitpid' and end['launch_sha256'] == hashes['start']
         and end['launch_tool_sha256'] == sha(saved / 'launch-tool-return.json')
         and end['log_sha256'] == sha(saved / 'driver.log') and end['result_sha256'] == hashes['result']
         and all(start[k] == end[k] for k in ('driver_pid', 'monitor_pid'))
         and all(type(end[k]) is int and end[k] == 0 for k in ('wait_status', 'exit_code'))
         and end['signal'] is None, 'origin launch or exit')
    complete(docs['result'], mode, json.loads(pins))
    check, = docs['review']['origins']
    need(check['origin'] == str(origin) and docs['review']['proof_job_run'] is False
         and check['copied_original_compiles'] == len(docs['result']['reused_modules'])
         and check['plan_modules'] == check['verified_successful_compiles']
         == row['modules'] and check['missing_success_markers'] == 0, 'incomplete compiler review')
    return dict(**row, **hashes, profile=profile, compile_only=mode,
                driver_sha256=start['driver_sha256']), {k: meta[k] for k in TOOLCHAIN}


def controls_for(build, profile, info, toolchain):
    """Predict even the eighth control, identity.json, before the audit begins."""
    helpers = {str(inc.CLOUD / f): sha(inc.CLOUD / f) for f in HELPERS}
    need(helpers == inc.HELPERS, 'driver helper list or hashes changed')
    snapshots = {str(build / 'controls' / Path(k).name): h for k, h in helpers.items()}
    identity = dict(schema='rocq_incremental_linux_identity_v1',
                    driver_sha256=helpers[str(inc.CLOUD / HELPERS[0])],
                    plan_sha256=info['plan_sha256'], source_pins_sha256=info['source_pins_sha256'],
                    helpers=helpers, helper_snapshots=snapshots,
                    profile=profile, compile_only=False, keep_going=False, compiler_timing=False,
                    resource_contract=inc.resource_contract(profile),
                    origins=[dict(path=str(BASE / o['name']), identity_sha256=o['identity'])
                             for o in info['origins']], **toolchain, **FLAGS)
    return {**snapshots, str(build / 'source-plan.json'): identity['plan_sha256'],
            str(build / 'source-pins.json'): identity['source_pins_sha256'],
            str(build / 'identity.json'): digest(encode(identity))}


def pin(name, profile, selection):
    """Return a proposed spec for external review. Its digest must be fixed separately."""
    info = selection.info
    registered(profile, selection)
    need(name not in {o['name'] for o in info['origins']}, 'build overlaps origin')
    need((EVIDENCE / valid_name(name) / 'delta.json').read_bytes() == selection.delta, 'joint delta')
    rows, environments = zip(*(compiler_pin(o) for o in info['origins']))
    need(all(env == environments[0] for env in environments), 'toolchain mismatch')
    info = dict(info, origins=list(rows))
    controls = controls_for(BASE / name, profile, info, environments[0])
    need(len(controls) == 8 and sha(CLOSED) == CLOSED_SHA, 'control set or receipt checker')
    argv = argv_for(name, profile, [BASE / o['name'] for o in rows])
    return dict(info, build=name, profile=profile, controls=controls, argv=argv,
                interpreter_sha256=sha(Path(argv[0])), monitor_sha256=sha(inc.CLOUD / 'driver_exit.py'),
                reviewer_sha256=sha(Path(__file__)), delta_helper_sha256=sha(inc.CLOUD / 'rocq_plan_delta.py'),
                closed_run_sha256=CLOSED_SHA)


def pinned(data, expected):
    need(digest(data) == expected, 'review spec digest')
    return json.loads(data)


def verify_owners(selection, spec):
    counts = Counter(selection.owners.values())
    names = [o['name'] for o in spec['origins']]
    need(list(selection.owners) == selection.plan['order']
         and [counts[n] for n in names] == spec['assignment']
         and digest(encode(selection.owners)) == spec['assignment_sha256'], 'origin assignment')


def check_inputs(files, controls, order, request):
    need(len(controls) == 8 and len(files) == 2 * len(order) + len(controls)
         and files == request['inputs'], 'request inputs')
    for path, value in files.items():
        need(sha(Path(path)) == value, path)


def review(phase, name, expected):
    folder = EVIDENCE / valid_name(name)
    build = BASE / name
    data = (folder / 'origins.json').read_bytes()
    spec = pinned(data, expected)
    selection = extended([o['name'] for o in spec['origins'][1:]])
    profile = spec['profile']
    verify_owners(selection, spec)
    need(encode(pin(name, profile, selection)) == data, 'changed selection, origin, driver or controls')
    order, entries, targets = (selection.plan[k] for k in ('order', 'modules', 'targets'))
    print('Compiler origins', dict(zip((o['name'] for o in spec['origins']), spec['assignment'], strict=True)))
    if phase == '--origins':
        print('Source union and compiler origins only. No kernel result. full_port_complete=false')
        return
    request_file, = [p for p in (build / 'evidence').glob('*/request.json')
                     if Path(read(p)['command'][0]).name == 'coqchk']
    argv = spec['argv']
    directory, result_file, expected_start = driver_exit.request(argv)
    launch = read(folder / 'launch-tool-return.json')
    start = read(folder / 'driver-start.json')
    need(directory == folder and result_file == build / 'result.json'
         and launch['tool'] == 'exec_command' and launch['arguments']['cmd'] == launch_command(argv)
         and launch['arguments']['workdir'] == str(driver_exit.ROOT)
         and type(launch['result']['session_id']) is int and launch['result']['session_id'] > 0,
         'launch command')
    need(start['kind'] == 'linux-driver-start' and all(start[k] == v for k, v in expected_start.items()),
         'driver start')
    identity = read(build / 'identity.json')
    request = read(request_file)
    provisional(start, request, identity)
    inc.fresh.verify_policy(request, inc.policies(profile))
    need(request['status'] == 'not_started' and request['exit_code'] is None
         and request['failure'] is None and request['expected_outputs'] == [], 'kernel request')
    admission = read(request_file.parent / 'admission.json')
    need(admission['effective_headroom_bytes'] >= 21 * inc.GIB, 'kernel admission')
    checker = PREFIX / 'bin/coqchk'
    need(request['command'] == [str(checker), '-o', '-R', '.', 'ConLeche'] +
         ['ConLeche.' + k for k in targets] and request['cwd'] == str(build), 'argv or cwd')
    need(request['executable'] == {'path': str(checker), 'sha256': sha(checker)} and
         request['executable']['sha256'] == identity['tool_sha256']['coqchk'], 'executable')
    controls = spec['controls']
    need(start['driver_sha256'] == identity['driver_sha256'] == controls[str(build / 'controls/rocq_incremental.py')]
         and request['runner_sha256'] == controls[str(build / 'controls/linux_job.py')], 'driver or runner')
    files = dict(controls)
    for module in order:
        marker = read(build / 'compiled' / (module + '.json'))
        parent = BASE / selection.owners[module] / 'compiled' / (module + '.json')
        need(marker['origin_marker'] == {'path': str(parent), 'sha256': sha(parent)}, module)
        original = read(parent)
        need(original['kind'] in ('compiled', 'reused_successful_linux_compile')
             and original['module'] == marker['module'] == module
             and original['source_sha256'] == marker['source_sha256']
             and original['object_sha256'] == marker['object_sha256']
             and original['dependencies'] == marker['dependencies']
             and all(doc[key] is False for doc in (original, marker)
                     for key in ('proof_acceptance', 'full_port_complete')), module + ' compiler marker')
        need(marker['dependencies'] == {dep: {'object_sha256': files[str(build / (dep + '.vo'))]}
                                        for dep in entries[module]['imports']}, module + ' direct objects')
        ref = original.get('original_compile_receipt', original)
        need(marker['kind'] == 'reused_successful_linux_compile' and marker['original_compile_receipt'] ==
             {k: ref[k] for k in ('receipt', 'receipt_sha256')}, module + ' original command')
        src = entries[module]
        need(marker['source_sha256'] == src['sha256'] == sha(driver_exit.ROOT / src['path']), module + ' source')
        files[str(build / (module + '.v'))] = src['sha256']
        files[str(build / (module + '.vo'))] = marker['object_sha256']
    check_inputs(files, controls, order, request)
    ordered = read(build / 'coqdep.json')
    inc.fresh.validate_order(ordered['order'], entries, order)
    links = read(build / 'dependency-adjacency.json')
    need(links['imports'] == {n: row['imports'] for n, row in entries.items()}, 'coqdep imports')
    print('Request SHA256', sha(request_file))
    print(len(files), 'inputs verified for', len(targets), 'targets and', len(order), 'modules')
    if phase == '--start':
        print('Inputs only. No kernel result. full_port_complete=false')
        return
    need(phase == '--finish' and sha(CLOSED) == CLOSED_SHA, 'receipt checker')
    complete(read(build / 'result.json'), False, order)
    loader = importlib.util.spec_from_file_location('closed_run', CLOSED)
    checker = importlib.util.module_from_spec(loader)
    loader.loader.exec_module(checker)
    checker.check_closed_run(folder, build, request_file, controls, PREFIX, order, entries, ordered, links,
                             request, admission, identity, launch, driver_exit.verify(argv))


def main(args):
    match args:
        case ['--preview', *extra]:
            info = extended(extra).info
            sys.stdout.buffer.write(encode(dict(info, scope='source projection only')))
        case ['--delta', *extra]:
            sys.stdout.buffer.write(extended(extra).delta)
        case ['--pin', name, profile, *extra]:
            sys.stdout.buffer.write(encode(pin(name, profile, extended(extra))))
        case [phase, name, expected] if phase in ('--origins', '--start', '--finish'):
            review(phase, name, expected)
        case _:
            raise SystemExit(__doc__)


if __name__ == '__main__':
    main(sys.argv[1:])
