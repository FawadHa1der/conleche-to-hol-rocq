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
origin = base / 'agua-pending-verdict-v9'
profile = 'agua-verdict'
request_file = build / 'evidence/20261215T235625-c81525cb46eb4f80b5a3074920e1a6d5/request.json'


def read(path):
    return json.loads(path.read_bytes())


identity = read(build / 'identity.json')
request = read(request_file)
for doc in (identity, request):
    need(doc['proof_acceptance'] is False and doc['full_port_complete'] is False, 'flags')
need(identity['profile'] == profile and identity['compile_only'] is False, 'audit selection')
need(identity['resource_contract'] == inc.resource_contract(profile), 'limits')
inc.fresh.verify_policy(request, inc.policies(profile))
need(identity['origins'] == [{'path': str(origin), 'identity_sha256': sha(origin / 'identity.json')}], 'origin')
for item, key in [('plan', 'plan_sha256'), ('pins', 'source_pins_sha256')]:
    name = item + '.json'
    need(sha(HERE / name) == sha(HERE.parent / origin.name / name) ==
         sha(build / ('source-' + name)) == identity[key], name)
plan = read(HERE / 'plan.json')
order, entries, targets = inc.validate_plan(plan, read(HERE / 'pins.json'))
inc.validate_profile(profile, entries, targets)
previous = read(HERE.parent / 'agua-loaded-elf-driver-v7/plan.json')['modules']
need(set(previous) == inc.closure(entries, ['AguaLELFChecker']), 'ELF modules')
need(all(previous[k] == entries[k] for k in previous), 'ELF inputs')
checker = base / 'opam/conleche-linux/bin/coqchk'
need(request['command'] == [str(checker), '-o', '-R', '.', 'ConLeche'] +
     ['ConLeche.' + k for k in targets] and request['cwd'] == str(build), 'argv or cwd')
need(request['executable'] == {'path': str(checker), 'sha256': sha(checker)} and
     request['executable']['sha256'] == identity['tool_sha256']['coqchk'], 'executable')
need(identity['helpers'] == inc.HELPERS, 'live helpers')
files = {str(build / 'controls' / Path(k).name): h for k, h in inc.HELPERS.items()}
need(files == identity['helper_snapshots'] and
     request['runner_sha256'] == files[str(build / 'controls/linux_job.py')], 'controls')
for name in ('source-plan.json', 'source-pins.json', 'identity.json'):
    files[str(build / name)] = sha(build / name)
for module in order:
    marker = read(build / 'compiled' / (module + '.json'))
    parent = origin / 'compiled' / (module + '.json')
    need(marker['origin_marker'] == {'path': str(parent), 'sha256': sha(parent)}, module)
    need(marker['object_sha256'] == read(parent)['object_sha256'], module + ' object')
    src = entries[module]
    need(marker['source_sha256'] == src['sha256'] == sha(HERE.parents[3] / src['path']), module + ' source')
    files[str(build / (module + '.v'))] = src['sha256']
    files[str(build / (module + '.vo'))] = marker['object_sha256']
need(files == request['inputs'], 'request inputs')
for path, digest in files.items():
    need(sha(Path(path)) == digest, path)
print('Request SHA256', sha(request_file))
print(len(files), 'inputs verified for', len(targets), 'targets and', len(order), 'modules')
print(len(previous), 'unchanged ELF module entries')
print('Inputs only. No kernel result. full_port_complete=false')
