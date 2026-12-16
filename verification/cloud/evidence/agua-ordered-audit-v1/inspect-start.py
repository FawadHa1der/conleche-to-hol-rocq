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
origins = [base / name for name in ['agua-ordered-workers-v3', 'agua-elf-linked-queue-v3']]
profile = 'agua-ordered'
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
expected = {}
arguments = []
base_plan = 'agua-elf-request-rows-v1'
for source in origins:
    pair_at_source = unpack((HERE.parent / base_plan / 'plan.json').read_bytes(),
                            read(HERE.parent / source.name / 'delta.json'))
    for i, name in enumerate(('source-plan.json', 'source-pins.json')):
        need((source / name).read_bytes() == pair_at_source[i], source.name + ' ' + name)
    _, _, source_targets = inc.validate_plan(*(json.loads(raw) for raw in pair_at_source))
    if source == origins[0]:
        arguments.extend(source_targets)
    prior = read(source / 'result.json')
    need(prior['status'] == 'compiled_diagnostic_not_kernel_checked' and prior['compile_only']
         and not any(prior[k] for k in ('proof_acceptance','full_port_complete','recursive_kernel_checked',
                                        'failed_modules','blocked_modules')), source.name)
    scope = read(source / 'source-plan.json')
    need(set(prior['reused_modules'] + prior['compiled_modules']) == set(scope['modules']), source.name)
    for module, entry in scope['modules'].items():
        need(plan['modules'][module] == entry, module + ' original source or imports')
        expected.setdefault(module, source)
need(expected.keys() == plan['modules'].keys(), 'union of selected inputs')
for prior_audit, count in [('agua-linked-audit-v1', 5535), ('x64-main-read-local-v4', 506)]:
    selected = unpack((HERE.parent / base_plan / 'plan.json').read_bytes(),
                      read(HERE.parent / prior_audit / 'delta.json'))
    prior_order, prior_entries, prior_targets = inc.validate_plan(*(json.loads(raw) for raw in selected))
    need(len(prior_order) == count and all(plan['modules'][m] == v for m,v in prior_entries.items()),
         prior_audit + ' input mismatch')
    arguments.extend(n for n in prior_targets if n not in arguments)
need(arguments == plan['targets'], 'combined target order')
need([list(expected.values()).count(p) for p in origins] == [5982, 20], 'origin assignment')
print('Compiler origins', {p.name: list(expected.values()).count(p) for p in origins})
order, entries, targets = inc.validate_plan(plan, json.loads(pair[1]))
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
need(len(entries) == 6002 and len(targets) == 57 and
     sum(len(v['imports']) for v in entries.values()) == 77164, 'ordered graph')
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
need(files == request['inputs'], 'request inputs')
for path, digest in files.items():
    need(sha(Path(path)) == digest, path)
print('Request SHA256', sha(request_file))
print(len(files), 'inputs verified for', len(targets), 'targets and', len(order), 'modules')
print(len(previous), 'unchanged verdict module entries')
print('Inputs only. No kernel result. full_port_complete=false')
