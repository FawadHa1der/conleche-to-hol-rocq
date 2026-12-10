"""Exercise only a bounded AST-extracted identity/error prefix with fictional callbacks."""
import ast, hashlib, json, types
from pathlib import Path
H = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-preservation-outer-source-v2')
old = ast.parse((H.parent / 'hol-remaining100-success-preservation-source-v1/launcher.py').read_bytes())
new = ast.parse((H / 'launcher.py').read_bytes())
defs = lambda t: {n.name: n for n in t.body if isinstance(n, ast.FunctionDef)}
olddefs = defs(old)
newdefs = defs(new)
main = newdefs['main']
body_try = next((n for n in main.body if isinstance(n, ast.Try)))
assert ast.unparse(body_try.body[0]) == 'launcher_identity = process_identity(os.getpid(), h)'
prefix = ast.parse('def fixture(process_identity):\n launcher_identity=None\n error=None\n').body[0]
handler = ast.ExceptHandler(type=ast.Name(id='BaseException', ctx=ast.Load()), name='exc', body=[body_try.handlers[0].body[0]])
prefix.body += [ast.Try(body=[body_try.body[0]], handlers=[handler], orelse=[], finalbody=[]), ast.parse('return launcher_identity,error').body[0]]
module = ast.fix_missing_locations(ast.Module(body=[prefix], type_ignores=[]))
ns = {'os': types.SimpleNamespace(getpid=lambda: 80001), 'h': {}}
exec(compile(module, 'identity-prefix-only', 'exec', dont_inherit=True, optimize=0), ns)
counts = {'positive': 0, 'structural': 0}
cases = []

def check(name, condition, structural=False):
    assert condition, name
    counts['structural' if structural else 'positive'] += 1
    cases.append(name)
identity = {'pid': 80001, 'pgrp': 80000, 'ppid': 70001, 'start_ticks': 999, 'state': 'R', 'raw_stat': 'fictional'}
check('successful identity prefix retained', ns['fixture'](lambda pid, h: identity) == (identity, None))
for exception in (OSError('denied fixture'), ValueError('malformed fixture'), RuntimeError('changed fixture')):

    def fail(pid, h):
        raise exception
    actual, error = ns['fixture'](fail)
    check('failed prefix preserved ' + type(exception).__name__, actual is None and error == {'type': type(exception).__name__, 'message': str(exception)})
for name in olddefs:
    if name != 'main':
        check('unchanged inherited function ' + name, ast.dump(olddefs[name], include_attributes=False) == ast.dump(newdefs[name], include_attributes=False), True)
text = (H / 'launcher.py').read_text()
check('unknown launcher identity omitted', "if launcher_identity is not None: outcome['launcher_identity']=launcher_identity" in text, True)
check('only identity read inside try', text.count('launcher_identity = process_identity(os.getpid(), h)') == 1 and body_try.body[0].lineno > body_try.lineno, True)
check('failed outcome still saved and printed', "save('outer-outcome.json', outcome)" in text and 'print(canonical(outcome), flush=True)' in text, True)
check('positive receipt parent enforced', "value['leader']['ppid']==runner_control_pid" in text, True)
result = {'schema': 'hol_remaining100_success_preservation_outer_boundary_pure_v2', 'counts': counts, 'total': sum(counts.values()), 'cases': cases, 'executed_only_identity_prefix_with_fictional_callbacks': True, 'actual_main_or_process_read_executed': False, 'proof_acceptance': False, 'full_port_complete': False}
with Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-preservation-independent-v2/reproduced-boundary-results.json').open('x') as f:
    json.dump(result, f, sort_keys=True, indent=2)
    f.write('\n')
print(json.dumps({'counts': counts, 'total': result['total'], 'actual_operational_calls': False}, sort_keys=True))
