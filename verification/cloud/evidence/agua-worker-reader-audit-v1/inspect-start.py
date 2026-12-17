"""Check the immutable inputs for this specific recursive kernel request."""
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
import rocq_incremental as inc
from rocq_incremental import need, sha

base = Path('/workspace/.proof-native')
build = base / HERE.name
origins = [base / name for name in ['agua-effects-audit-v2', 'agua-worker-reader-joined-v1']]
profile = 'agua-worker-reader'
request_file, = [p for p in (build / 'evidence').glob('*/request.json')
                 if Path(json.loads(p.read_bytes())['command'][0]).name == 'coqchk']


def read(path):
    return json.loads(path.read_bytes())


import driver_exit
import shlex

prefix = base / 'opam/conleche-linux'
inputs = 'verification/cloud/evidence/' + HERE.name + '/inputs/'
argv = [sys.executable, '-B', '-u', 'verification/cloud/rocq_incremental.py',
        '--plan', inputs + 'plan.json', '--source-pins', inputs + 'pins.json',
        '--prefix', str(prefix), '--profile', profile]
for folder in ('linux-generated', 'checker-byte-groups-v1', 'checker-link-segments-v3'):
    argv.extend(['--source-root', str(base / folder)])
for origin in origins:
    argv.extend(['--origin', str(origin)])
argv.extend(['--build', str(build)])
folder, result_file, expected_start = driver_exit.request(argv)
launch = read(HERE / 'launch-tool-return.json')
start = read(HERE / 'driver-start.json')
cmd = 'exec ' + shlex.join(argv[:3] + [driver_exit.MONITOR] + argv[3:])
need(folder == HERE and result_file == build / 'result.json'
     and launch['tool'] == 'exec_command' and launch['arguments']['cmd'] == cmd
     and launch['arguments']['workdir'] == str(HERE.parents[3])
     and type(launch['result']['session_id']) is int and launch['result']['session_id'] > 0,
     'launch command')
need(start['kind'] == 'linux-driver-start' and all(start[k] == v for k, v in expected_start.items())
     and all(start[k] is False for k in inc.FLAGS), 'driver start')
identity = read(build / 'identity.json')
request = read(request_file)
for doc in (identity, request):
    need(doc['proof_acceptance'] is False and doc['full_port_complete'] is False, 'flags')
need(identity['profile'] == profile and identity['compile_only'] is False, 'audit selection')
need(identity['keep_going'] is False and identity['compiler_timing'] is False
     and 'trial_seconds' not in identity and identity['driver_sha256'] == start['driver_sha256'],
     'unexpected driver or diagnostic mode')
need(identity['resource_contract'] == inc.resource_contract(profile)
     and inc.policies(profile) == inc.fresh.runner_policy(21600, 14 * inc.GIB), 'limits')
inc.fresh.verify_policy(request, inc.policies(profile))
need(request['status'] == 'not_started' and request['exit_code'] is None
     and request['failure'] is None and request['expected_outputs'] == [], 'kernel request')
admission = read(request_file.parent / 'admission.json')
need(admission['effective_headroom_bytes'] >= 21 * inc.GIB, 'kernel admission')
need(identity['origins'] == [{'path': str(origin), 'identity_sha256': sha(origin / 'identity.json')} for origin in origins], 'origin')
from rocq_plan_delta import unpack
base_plan = (HERE.parent / 'agua-elf-request-rows-v1/plan.json').read_bytes()
via = HERE.parent / 'agua-output-report-v1/delta.json'
need(sha(via) == '5a54cf249d839a99958f0d35098d36e55241fb9f0fe7d6b2ca0140c0f09ddd10', 'shared source delta')
shared, _ = unpack(base_plan, read(via))
need(sha(HERE / 'delta.json') == '4844c67997c64685da6a7f4e9ea5688750bd86396853ead98354c120672335b8', 'joint source delta')


def inspect_plan(directory, raw, meta):
    for data, name, key in zip(raw, ('source-plan.json', 'source-pins.json'),
                               ('plan_sha256', 'source_pins_sha256')):
        path = directory / name
        need(path.read_bytes() == data and sha(path) == meta[key], directory.name + ' ' + name)
    return inc.validate_plan(*(json.loads(data) for data in raw))


order, entries, targets = inspect_plan(build, unpack(shared, read(HERE / 'delta.json')), identity)
expected = {}
roster = []
expected_order = []
origin_pins = {
    'agua-effects-audit-v2': ('c96289b2c7ff900ce8b74f8866e30bb24de70b1f15aebc0e54eb66d73f933814',
                               '8da5816d63a03cb6e17eca3ac8daf6af7c08ca56b6af6034b7b80fee0dd56479'),
    'agua-worker-reader-joined-v1': ('fb94335f8008070d1d38db432e100094d9dbea0073cb7c4bdeb9705402dfdcd1',
                                      'a2bce7bf21b16763ee94e3f6557b6b3b50aea6a08caf086654733555e5152da4'),
}
# The effects origin is itself a recursive build. Every chosen module still
# needs its compiler receipt. The previous kernel result gives no credit here.
for source, parent, count, digest, mode, diagnostic in [
        (origins[0], shared, 7032, 'c0e1bd5f6be80e5d57fd757c312131c2b59e27b6e335c17c42c3930781b419a8', 'agua-effects', False),
        (origins[1], shared, 4012, '8ba5f1dd8b1743556e67cdad6b7333baa359cf8463dd51532b4f46abcfa2ad62', 'agua', True)]:
    path = HERE.parent / source.name / 'delta.json'
    need(sha(path) == digest, 'source delta ' + source.name)
    need((sha(source / 'identity.json'), sha(source / 'result.json')) == origin_pins[source.name],
         'different compiler origin ' + source.name)
    meta = read(source / 'identity.json')
    need(meta['profile'] == mode and meta['compile_only'] is diagnostic
         and meta['proof_acceptance'] is False and meta['full_port_complete'] is False,
         source.name + ' origin identity')
    for key in ('tool_sha256', 'library_sha256', 'runtime'):
        need(meta[key] == identity[key], key)
    sequence, old, roots = inspect_plan(source, unpack(parent, read(path)), meta)
    inc.validate_profile(mode, old, roots)
    need(len(old) == count, 'origin reachability')
    need(inc.closure(entries, roots) == old.keys(), 'changed origin reachability')
    expected_order.extend(m for m in sequence if m not in expected)
    if diagnostic:
        overlap = old.keys() & expected.keys()
        need(len(roots) == 21 and roots[:7] == roster[-7:], 'common roots')
        need(len(overlap) == 3927 and inc.closure(entries, roots[:7]) == overlap, 'common closure')
        roster.extend(roots[7:])
    else:
        need(len(roots) == 94, 'effects roots')
        roster.extend(roots)
    for m, row in old.items():
        need(entries[m] == row, 'different origin source, path or imports for ' + m)
        expected.setdefault(m, source)
need(targets == roster, 'target order')
need(order == expected_order, 'module order')
need(expected.keys() == entries.keys(), 'union of selected inputs')
need([list(expected.values()).count(p) for p in origins] == [7032, 85], 'origin assignment')
print('Compiler origins', {p.name: list(expected.values()).count(p) for p in origins})
inc.validate_profile(profile, entries, targets)
previous = read(HERE.parent / 'agua-pending-verdict-v10/plan.json')['modules']
need(set(previous) == inc.closure(entries, inc.VERDICT_TARGETS), 'verdict modules')
need(all(previous[k] == entries[k] for k in previous), 'verdict inputs')
need(inc.closure_digest(entries, inc.RETURN_TARGETS) == inc.RETURN_CLOSURE_SHA256, 'return inputs')
need(inc.elf_closure_digest(entries) == inc.ELF_CLOSURE_SHA256, 'checker inputs')
need(len(inc.closure(entries, inc.RETURN_TARGETS)) == 2062, 'return count')
checker = base / 'opam/conleche-linux/bin/coqchk'
need(request['command'] == [str(checker), '-o', '-R', '.', 'ConLeche'] +
     ['ConLeche.' + k for k in targets] and request['cwd'] == str(build), 'argv or cwd')
need(request['executable'] == {'path': str(checker), 'sha256': sha(checker)} and
     request['executable']['sha256'] == identity['tool_sha256']['coqchk'], 'executable')
need(identity['helpers'] == inc.HELPERS, 'live helpers')
need(len(entries) == 7117 and len(targets) == 108 and
     sum(len(v['imports']) for v in entries.values()) == 96572, 'worker and reader graph')
files = {str(build / 'controls' / Path(k).name): h for k, h in inc.HELPERS.items()}
need(files == identity['helper_snapshots'] and
     request['runner_sha256'] == files[str(build / 'controls/linux_job.py')], 'controls')
for name in ('source-plan.json', 'source-pins.json', 'identity.json'):
    files[str(build / name)] = sha(build / name)
controls = dict(files)
for module in order:
    marker = read(build / 'compiled' / (module + '.json'))
    parent = expected[module] / 'compiled' / (module + '.json')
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
    need(marker['source_sha256'] == src['sha256'] == sha(HERE.parents[3] / src['path']), module + ' source')
    files[str(build / (module + '.v'))] = src['sha256']
    files[str(build / (module + '.vo'))] = marker['object_sha256']
need(len(files) == 14242 and files == request['inputs'], 'request inputs')
for path, digest in files.items():
    need(sha(Path(path)) == digest, path)
ordered = read(build / 'coqdep.json')
inc.fresh.validate_order(ordered['order'], entries, order)
links = read(build / 'dependency-adjacency.json')
need(links['imports'] == {n: row['imports'] for n, row in entries.items()}, 'coqdep imports')
print('Request SHA256', sha(request_file))
print(len(files), 'inputs verified for', len(targets), 'targets and', len(order), 'modules')
print(len(previous), 'unchanged verdict module entries')
print('Inputs only. No kernel result. full_port_complete=false')
