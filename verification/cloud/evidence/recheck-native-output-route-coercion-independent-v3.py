"""Repeat the retained pure coercion check with durable source and collection.

The preceding inline result remains untouched. Its exact tool terminal was not
available after output truncation; this successor records the same two cases.
No author main, Lean runtime, environment, provider, process or collector runs.
"""
from pathlib import Path
import ast
import copy
import hashlib
import json
import os
import sys

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
OUT = C / 'evidence/native-explicit-theorem-output-route-independent-v3'
DEST = OUT / 'prior-coercion-collected-recheck.json'
pins = {}
blocked = []


def guard(event, args):
    if event == 'open' and isinstance(args[0], (str, bytes, os.PathLike)):
        path = Path(os.fsdecode(args[0])).absolute()
        mode, flags = args[1] or '', args[2] if len(args) > 2 else 0
        write = any(x in mode for x in 'wax+') or flags & (os.O_WRONLY | os.O_RDWR | os.O_CREAT)
        if not (path == DEST if write else path.is_relative_to(ROOT)):
            blocked.append({'event': event, 'path': str(path)})
            raise RuntimeError('outside repository-only review')
    if event.startswith(('subprocess.', 'socket.')) or event in ('os.system', 'os.fork', 'os.posix_spawn'):
        blocked.append({'event': event})
        raise RuntimeError('process/network forbidden')


sys.addaudithook(guard)


def read(path, expected=None):
    assert path.is_relative_to(ROOT) and path.resolve() == path
    raw = path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    assert expected is None or sha == expected
    pins[str(path)] = {'bytes': len(raw), 'sha256': sha}
    return raw


prior = json.loads(read(OUT / 'prior-coercion-independent-reproduction.json',
    '681571cbc21dbe554d72e9f0580ab5636ceab03488850f517bc531c619f65987'))
cases = []
for version, sha, expected in (
    (1, '49b922bf744999313d9452848113e944408a58d308e8151e7d3c5942b71cb221', True),
    (2, '286fca1d7d12947af80581bcfe112d35f198d74dcb9d0c9a639a0daba7372668', False),
):
    source_path = C / f'evidence/freeze-native-theorem-output-route-source-v{version}.py'
    tree = ast.parse(read(source_path, sha))
    wanted = {'digest', 'check_interface'} | ({'strict_literals'} if version == 2 else set())
    functions = [node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name in wanted]
    assert len(functions) == len(wanted)
    namespace = {'hashlib': hashlib}
    exec(compile(ast.fix_missing_locations(ast.Module(body=functions, type_ignores=[])),
                 str(source_path) + ' [pure functions only]', 'exec'), namespace)
    interface_path = C / f'evidence/native-explicit-theorem-output-route-source-v{version}/successor-interface.json'
    interface = json.loads(read(interface_path, prior['checked_files'][str(interface_path)]['sha256']))
    namespace['check_interface'](interface)
    mutated = copy.deepcopy(interface)
    assert mutated['raw_records']['header_added_fields']['stderrAsMessages'] is False
    mutated['raw_records']['header_added_fields']['stderrAsMessages'] = 0
    try:
        namespace['check_interface'](mutated)
        accepted = True
    except AssertionError:
        accepted = False
    assert accepted is expected
    cases.append({'case': f'frozen V{version} numeric0 substitution',
                  'expected_acceptance': expected, 'observed_acceptance': accepted, 'passed': True})

assert len(prior['cases']) == 2 and all(c['passed'] for c in prior['cases'])
assert not blocked
result = {
    'schema': 'native_output_route_prior_coercion_collected_recheck_v3',
    'reason_for_repeat': 'Preserve the two-case inline artifact and obtain retained recheck source plus exact terminal collection.',
    'prior_inline_result_preserved': True, 'checked_files': pins,
    'cases': cases, 'passed': 2, 'total': 2,
    'pure_functions_only': True, 'prohibited_access_attempts': blocked,
    'actual_Lean_or_collector_execution': False, 'candidate_changed': False,
    'proof_acceptance': False, 'full_port_complete': False,
}
with DEST.open('x') as file:
    json.dump(result, file, indent=2, sort_keys=True, allow_nan=False)
    file.write('\n')
print('2/2 pure historical-counterexample rechecks passed; no Lean or collector execution', flush=True)
