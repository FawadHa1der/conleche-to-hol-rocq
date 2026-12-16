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
origins = [base / name for name in ['agua-open-combined-v2']]
profile = 'agua-open-combined'
request_file, = [p for p in (build / 'evidence').glob('*/request.json')
                 if Path(json.loads(p.read_bytes())['command'][0]).name == 'coqchk']


def read(path):
    return json.loads(path.read_bytes())


identity = read(build / 'identity.json')
request = read(request_file)
for doc in (identity, request):
    need(doc['proof_acceptance'] is False and doc['full_port_complete'] is False, 'flags')
need(identity['profile'] == profile and identity['compile_only'] is False, 'audit selection')
need(identity['resource_contract'] == inc.resource_contract(profile), 'limits')
inc.fresh.verify_policy(request, inc.policies(profile))
need(identity['origins'] == [{'path': str(origin), 'identity_sha256': sha(origin / 'identity.json')} for origin in origins], 'origin')
from rocq_plan_delta import unpack
pair = unpack((HERE.parent / 'agua-elf-request-rows-v1/plan.json').read_bytes(), read(HERE / 'delta.json'))
for i, (item, key) in enumerate([('plan', 'plan_sha256'), ('pins', 'source_pins_sha256')]):
    path = build / ('source-' + item + '.json')
    need(path.read_bytes() == pair[i] and sha(path) == identity[key], item + ' delta or hash')
plan = json.loads(pair[0])
origin, = origins
need(sha(HERE / 'delta.json') == sha(HERE.parent / origin.name / 'delta.json')
     == 'e2a26b170d8d13f7e4ceaaf2e86f9eefc4b90a7b8f1a56bb57658a8ba90b017e', 'frozen source delta')
for i, name in enumerate(('source-plan.json', 'source-pins.json')):
    need((origin / name).read_bytes() == pair[i], 'compiled source ' + name)
parent_identity = read(origin / 'identity.json')
need(parent_identity['plan_sha256'] == identity['plan_sha256']
     and parent_identity['source_pins_sha256'] == identity['source_pins_sha256']
     and parent_identity['compile_only'] is True, 'diagnostic identity')
for key in ('tool_sha256', 'library_sha256', 'runtime'):
    need(parent_identity[key] == identity[key], key)
prior = read(origin / 'result.json')
need(prior['status'] == 'compiled_diagnostic_not_kernel_checked' and prior['compile_only'] is True
     and all(prior[key] is False for key in ('proof_acceptance', 'full_port_complete',
                                              'recursive_kernel_checked', 'partial_certificate_issued'))
     and not prior['failed_modules'] and not prior['blocked_modules'], 'incomplete origin')
order, entries, targets = inc.validate_plan(plan, json.loads(pair[1]))
need(sorted(prior['reused_modules'] + prior['compiled_modules']) == sorted(order),
     'diagnostic module accounting')
expected = {name: origin for name in order}
for name, count, changed in [('agua-open-startup-all-v1', 6199, 0),
                             ('agua-ordered-audit-v1', 6002, 53),
                             ('agua-loaded-startup-v12', 3826, 51),
                             ('agua-linked-audit-v1', 5535, 32),
                             ('x64-main-read-local-v4', 506, 0)]:
    selected = unpack((HERE.parent / 'agua-elf-request-rows-v1/plan.json').read_bytes(),
                      read(HERE.parent / name / 'delta.json'))
    _, old, roots = inc.validate_plan(*(json.loads(raw) for raw in selected))
    need(len(old) == count and old.keys() <= entries.keys(), 'prior coverage: ' + name)
    need(sum(entries[n] != v for n, v in old.items()) == changed, 'prior changes: ' + name)
    if name == 'agua-open-startup-all-v1':
        need(targets[:68] == roots and inc.closure_digest(old, roots) ==
             '95439615111e1cdbfb61e7ea33255d204d7ca4153903aed68ac025230a24ff48', 'open baseline')
        need(entries.keys() - old.keys() == {'AguaLPendingPinAnon', 'AguaLPendingPinSeven',
             'AguaLPendingSliceCursor', 'AguaLPendingSliceDirect', 'AguaLELFBufferedTrace'},
             'combined additions')
    if name == 'agua-ordered-audit-v1':
        need(targets[:57] == roots and inc.closure_digest(old, roots) == inc.ORDERED_CLOSURE_SHA256,
             'ordered baseline')
    if name == 'agua-linked-audit-v1':
        need(inc.closure_digest(old, roots) == inc.LINKED_CLOSURE_SHA256, 'linked baseline')
    print(name, count, 'covered modules,', changed, 'revised entries')
print('Compiler origins', {origin.name: len(expected)})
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
need(len(entries) == 6204 and len(targets) == 71 and
     sum(len(v['imports']) for v in entries.values()) == 81157, 'combined graph')
files = {str(build / 'controls' / Path(k).name): h for k, h in inc.HELPERS.items()}
need(files == identity['helper_snapshots'] and
     request['runner_sha256'] == files[str(build / 'controls/linux_job.py')], 'controls')
for name in ('source-plan.json', 'source-pins.json', 'identity.json'):
    files[str(build / name)] = sha(build / name)
for module in order:
    marker = read(build / 'compiled' / (module + '.json'))
    parent = expected[module] / 'compiled' / (module + '.json')
    need(marker['origin_marker'] == {'path': str(parent), 'sha256': sha(parent)}, module)
    need(marker['object_sha256'] == read(parent)['object_sha256'], module + ' object')
    original = read(parent)
    ref = original.get('original_compile_receipt', original)
    need(marker['kind'] == 'reused_successful_linux_compile' and marker['original_compile_receipt'] ==
         {k: ref[k] for k in ('receipt', 'receipt_sha256')}, module + ' original command')
    src = entries[module]
    need(marker['source_sha256'] == src['sha256'] == sha(HERE.parents[3] / src['path']), module + ' source')
    files[str(build / (module + '.v'))] = src['sha256']
    files[str(build / (module + '.vo'))] = marker['object_sha256']
need(len(files) == 12416 and files == request['inputs'], 'request inputs')
for path, digest in files.items():
    need(sha(Path(path)) == digest, path)
print('Request SHA256', sha(request_file))
print(len(files), 'inputs verified for', len(targets), 'targets and', len(order), 'modules')
print(len(previous), 'unchanged verdict module entries')
print('Inputs only. No kernel result. full_port_complete=false')
