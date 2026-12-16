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
origins = [base / name for name in ['agua-open-combined-v2', 'agua-pin-calls-v4', 'agua-concrete-return-v1']]
profile = 'agua-boot'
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
need(sha(HERE / 'delta.json') == '2c3ac44dce0448ae76be39d27b6b593d347766de13b492bf9814b342fdcc3078', 'joint source delta')
order, entries, targets = inc.validate_plan(plan, json.loads(pair[1]))
base_plan = (HERE.parent / 'agua-elf-request-rows-v1/plan.json').read_bytes()
# Only the reachable closure of ConcreteTrace participates from the third
# plan. The independent SliceApply retry has an obsolete SliceReturns.
rosters = []
expected = {}
for i, (source, count, digest) in enumerate(zip(origins, [6204, 6210, 6179], ['e2a26b170d8d13f7e4ceaaf2e86f9eefc4b90a7b8f1a56bb57658a8ba90b017e', '5c3b3014786b5ba9e7b4dc80818f96894ea15eef4a950a4d673bde24e2890292', '9780865ccc86549238c7217ff7813837cab7ed2d069ef07ecfab60e163012a72'])):
    path = HERE.parent / source.name / 'delta.json'
    need(sha(path) == digest, 'source delta ' + source.name)
    parts = unpack(base_plan, read(path))
    meta = read(source / 'identity.json')
    need(meta['compile_only'] is True and meta['proof_acceptance'] is False
         and meta['full_port_complete'] is False, 'diagnostic identity')
    for key in ('tool_sha256', 'library_sha256', 'runtime'):
        need(meta[key] == identity[key], key)
    for part, (fname, key) in enumerate([('source-plan.json', 'plan_sha256'),
                                         ('source-pins.json', 'source_pins_sha256')]):
        need((source / fname).read_bytes() == parts[part] and sha(source / fname) == meta[key],
             source.name + ' ' + fname)
    _, old, roots = inc.validate_plan(*(json.loads(raw) for raw in parts))
    if i == 0:
        inc.validate_profile('agua-open-combined', old, roots)
    if i == 2:
        need(roots == ['AguaLELFConcreteTrace', 'AguaLPendingSliceApply'], 'trace selection')
        roots = roots[:1]
    rosters.append(roots)
    chosen = inc.closure(old, roots)
    need(len(chosen) == count, 'origin reachability')
    for m in chosen:
        need(entries[m] == old[m], 'different origin source or imports for ' + m)
        expected.setdefault(m, source)
need(targets == rosters[0] + rosters[2] + rosters[1], 'target order')
need(expected.keys() == entries.keys(), 'union of selected inputs')
need([list(expected.values()).count(p) for p in origins] == [6204, 31, 2], 'origin assignment')
need({m for m, src in expected.items() if src == origins[2]} ==
     {'AguaLELFConcreteSource', 'AguaLELFConcreteTrace'}, 'trace contribution')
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
need(len(entries) == 6237 and len(targets) == 75 and
     sum(len(v['imports']) for v in entries.values()) == 82113, 'boot graph')
files = {str(build / 'controls' / Path(k).name): h for k, h in inc.HELPERS.items()}
need(files == identity['helper_snapshots'] and
     request['runner_sha256'] == files[str(build / 'controls/linux_job.py')], 'controls')
for name in ('source-plan.json', 'source-pins.json', 'identity.json'):
    files[str(build / name)] = sha(build / name)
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
    ref = original.get('original_compile_receipt', original)
    need(marker['kind'] == 'reused_successful_linux_compile' and marker['original_compile_receipt'] ==
         {k: ref[k] for k in ('receipt', 'receipt_sha256')}, module + ' original command')
    src = entries[module]
    need(marker['source_sha256'] == src['sha256'] == sha(HERE.parents[3] / src['path']), module + ' source')
    files[str(build / (module + '.v'))] = src['sha256']
    files[str(build / (module + '.vo'))] = marker['object_sha256']
need(len(files) == 12482 and files == request['inputs'], 'request inputs')
for path, digest in files.items():
    need(sha(Path(path)) == digest, path)
print('Request SHA256', sha(request_file))
print(len(files), 'inputs verified for', len(targets), 'targets and', len(order), 'modules')
print(len(previous), 'unchanged verdict module entries')
print('Inputs only. No kernel result. full_port_complete=false')
