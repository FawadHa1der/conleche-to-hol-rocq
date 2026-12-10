"""AST-selected pure/source checks only. Never calls main, files, scanner, runner or archive helpers."""
import ast, base64, copy, datetime, hashlib, json, re, stat
from pathlib import Path
HERE = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-preservation-source-v1')
I = HERE.parent / 'hol-remaining100-success-preservation-inventory-v1'

def parse(path):
    return ast.parse(path.read_bytes(), filename=str(path))

def select(tree, names, ns):
    nodes = [n for n in tree.body if isinstance(n, (ast.FunctionDef, ast.ClassDef)) and n.name in names]
    assert {n.name for n in nodes} == set(names)
    exec(compile(ast.Module(body=nodes, type_ignores=[]), 'pure-selected', 'exec', dont_inherit=True, optimize=0), ns)

def literals(tree, ns):
    for n in tree.body:
        if isinstance(n, ast.Assign):
            exec(compile(ast.Module(body=[n], type_ignores=[]), 'pure-constants', 'exec'), ns)
counts = {'positive': 0, 'refusal': 0, 'structural': 0}
labels = []

def check(label, fn, refuse=False, structural=False):
    try:
        result = fn()
    except (ValueError, RuntimeError, KeyError, TypeError, AssertionError):
        assert refuse, label + ' unexpectedly refused'
        counts['refusal'] += 1
    else:
        assert not refuse, label + ' unexpectedly accepted'
        if structural:
            assert result, label
        counts['structural' if structural else 'positive'] += 1
    labels.append(label)
worker = parse(HERE / 'worker.py')
ns = {'Path': Path, 're': re, 'stat': stat, 'json': json, 'base64': base64}
literals(worker, ns)
select(worker, ('need', 'same', 'lexical', 'validate_inventory', 'validate_plan', 'validate_retained_evidence'), ns)
inventory = json.loads((I / 'inventory.json').read_bytes())
observation = json.loads((I / 'inventory-observation.json').read_bytes())
plan = json.loads((HERE / 'extra-controls.json').read_bytes())
recipe = json.loads((HERE / 'launch-recipe.json').read_bytes())
check('complete frozen finite inventory', lambda: ns['validate_inventory'](inventory, observation))
check('closed source-only controls', lambda: ns['validate_plan'](plan))

def inv_mutate(change):
    x = copy.deepcopy(inventory)
    y = copy.deepcopy(observation)
    change(x, y)
    ns['validate_inventory'](x, y)
name = next((k for k, v in inventory.items() if v['kind'] == 'file'))
mutations = {'missing member': lambda x, y: x.pop(name), 'extra member': lambda x, y: x.update({'extra': copy.deepcopy(x[name])}), 'hardlinked payload': lambda x, y: x[name].update(nlink=2), 'invalid hash': lambda x, y: x[name].update(sha256='bad'), 'boolean size': lambda x, y: x[name].update(size=True), 'special mode': lambda x, y: x[name].update(mode=stat.S_IFIFO | 384), 'extra metadata': lambda x, y: x[name].update(extra=True), 'wrong label': lambda x, y: x.update({'wrong': x.pop(name)}), 'noncanonical path': lambda x, y: x[name].update(path='/workspace/../secret'), 'environment path': lambda x, y: x[name].update(path='/workspace/.env'), 'external payload reembedded': lambda x, y: x[name].update(path=next(iter(ns['EXTERNAL']))), 'changed root': lambda x, y: y['roots'].update({'producer-build': '/workspace/different'}), 'changed observed bytes': lambda x, y: y.update(file_bytes=0), 'false inventory pass': lambda x, y: y.update(before_after_identical=False), 'fabricated terminal': lambda x, y: y.update(original42729_terminal_still_lost=False), 'unlisted prior payload': lambda x, y: y['external_old_payloads'].pop(next(iter(y['external_old_payloads']))), 'historical payload read claim': lambda x, y: y.update(external_payload_bytes_read=True), 'inventory proof authority': lambda x, y: y.update(proof_acceptance=True)}
for label, fn in mutations.items():
    check(label, lambda fn=fn: inv_mutate(fn), refuse=True)

def plan_mutate(change):
    x = copy.deepcopy(plan)
    change(x)
    ns['validate_plan'](x)
for key in ('execution_authorization', 'proof_acceptance', 'full_port_complete'):
    check('source plan ' + key, lambda key=key: plan_mutate(lambda x: x.update({key: True})), refuse=True)
for label, fn in {'plan unknown key': lambda x: x.update(other=True), 'plan wrong policy': lambda x: x['policy'].update(timeout_seconds=1), 'plan wrong destination': lambda x: x.update(destination='/workspace/wrong'), 'plan missing worker': lambda x: x['extra_controls'].pop(str(ns['WORKER'])), 'plan missing inventory': lambda x: x['extra_controls'].pop(str(ns['INV'])), 'plan invalid digest': lambda x: x['extra_controls'].update({str(ns['WORKER']): 'template'}), 'plan self digest': lambda x: x['extra_controls'].update({str(ns['PLAN']): 'a' * 64})}.items():
    check(label, lambda fn=fn: plan_mutate(fn), refuse=True)
before = copy.deepcopy(inventory)
by_path = {x['path']: x for x in before.values()}
C = ns['CLOUD']
roots = ns['ROOTS']
raw = b'{"status":"fictional runner fixture"}\n'
transcript = by_path[str(Path(roots['auditor-outer']) / 'runner-combined-output.bin')]
transcript['sha256'] = hashlib.sha256(raw).hexdigest()
outcome = {'runner_combined_output': {'data': base64.b64encode(raw).decode(), 'sha256': transcript['sha256'], 'byte_count': len(raw)}}
terminal = {'tool': 'write_stdin', 'session_id': 98727, 'arguments': {'session_id': 98727}, 'tool_result': {'exit_code': 0, 'output': json.dumps(outcome)}}
acceptance = {'schema': 'hol_linux_mathematical_prefix342_root_acceptance_v1', 'issuer': 'root', 'component_replay_accepted': True, 'accepted_mathematical_source_prefix': 342, 'new_command_count': 106, **{k: False for k in ('original_tool_terminal_collected', 'original_parent_exit_reobserved', 'compiler_launch_authorized', 'port_proof_acceptance', 'full_port_complete')}}
disposition = {'schema': 'hol_remaining100_completed_audit_root_terminal_disposition_v1', 'issuer': 'root', 'status': 'read_only_completed_auditor_report_verified', 'new_audit_tool_terminal_collected': True, 'new_audit_tool_exit_code': 0, **{k: False for k in ('original_tool_terminal_collected', 'original_parent_exit_reobserved', 'compiler_launch_authorized', 'proof_acceptance', 'full_port_complete')}}
result = {'commands': [{'attempt': str(Path(x['path']).parent), 'receipt_sha256': x['sha256']} for n, x in before.items() if n.startswith('producer-evidence/') and n.endswith('/receipt.json')], 'status': 'fresh_remaining100_exact516_exports_and_state_extension_passed', 'full_port_complete': False, 'port_proof_acceptance': False, 'replay_attempt': str(Path(roots['producer-evidence']) / '20261204T125932-8d2e1aa8b9d540fc9d684d819c72dccc')}
docs = {str(C / 'hol-linux-math-prefix342-root-acceptance-v1.json'): acceptance, str(C / 'hol-remaining100-completed-audit-root-terminal-disposition-v1.json'): disposition, str(Path(roots['producer-build']) / 'remaining100-result.json'): result, str(Path(roots['auditor-outer']) / 'tool-terminal-collection.json'): terminal, str(Path(roots['auditor-outer']) / 'outer-outcome.json'): outcome}
ns['strict_json'] = json.loads

def fake_bytes(path, digest):
    assert str(path) in docs or str(path) == transcript['path']
    return raw if str(path) == transcript['path'] else json.dumps(docs[str(path)]).encode()
ns['file_bytes'] = fake_bytes
check('synthetic complete retained boundaries', lambda: ns['validate_retained_evidence'](before))
for label, target, key, value in [('lost original terminal restored', acceptance, 'original_tool_terminal_collected', True), ('compiler accepted by archive', acceptance, 'compiler_launch_authorized', True), ('wrong root prefix', acceptance, 'accepted_mathematical_source_prefix', 242), ('wrong command count', acceptance, 'new_command_count', 105), ('auditor terminal missing', disposition, 'new_audit_tool_terminal_collected', False), ('auditor nonzero', disposition, 'new_audit_tool_exit_code', 1), ('wrong actual session', terminal, 'session_id', 42729), ('producer full authority', result, 'full_port_complete', True)]:
    old = target[key]
    target[key] = value
    check(label, lambda: ns['validate_retained_evidence'](before), refuse=True)
    target[key] = old
cmd = result['commands'].pop()
check('omitted original receipt', lambda: ns['validate_retained_evidence'](before), refuse=True)
result['commands'].append(cmd)
old = terminal['tool_result']['output']
terminal['tool_result']['output'] = '{}'
check('complete terminal envelope mismatch', lambda: ns['validate_retained_evidence'](before), refuse=True)
terminal['tool_result']['output'] = old
old = outcome['runner_combined_output']['data']
outcome['runner_combined_output']['data'] = 'eA=='
terminal['tool_result']['output'] = json.dumps(outcome)
check('raw transcript mismatch', lambda: ns['validate_retained_evidence'](before), refuse=True)
outcome['runner_combined_output']['data'] = old
terminal['tool_result']['output'] = json.dumps(outcome)
oldtree = parse(HERE.parent / 'preserve-hol-completed-audit-failure-v1.py')
olddefs = {n.name: ast.dump(n, include_attributes=False) for n in oldtree.body if isinstance(n, ast.FunctionDef)}
newdefs = {n.name: ast.dump(n, include_attributes=False) for n in worker.body if isinstance(n, ast.FunctionDef)}
conserved = json.loads((HERE / 'inherited-helper-asts.json').read_bytes())['unchanged_functions']
for name in conserved:
    check('unchanged archive helper ' + name, lambda name=name: olddefs[name] == newdefs[name], structural=True)
loader = (HERE / 'exact-source-dispatch-guard.py.txt').read_text()
outer = (HERE / 'launcher.py').read_text()
outertree = ast.parse(outer)
check('same-buffer source compile loader', lambda: 'source=bound(p,h)' in loader and 'compile(source,p,' in loader, structural=True)
check('isolated exact runner flags', lambda: recipe['runner_command_argv'][1:5] == ['-I', '-B', '-c', loader], structural=True)
check('isolated exact worker flags', lambda: recipe['worker_command_argv'][1:5] == ['-I', '-B', '-c', loader], structural=True)
check('strict runner parent receipt', lambda: "value['leader']['ppid']==runner_control_pid" in outer, structural=True)
check('supported launcher identity', lambda: 'launcher_process_identity' not in outer and "'launcher_identity'" in outer, structural=True)
check('supported runner identity', lambda: 'runner_process_identity' not in outer and "'runner_identity'" in outer, structural=True)
check('receipt control recorded', lambda: "outcome['control_pids'].append(runner.pid)" in outer, structural=True)
check('raw parent alias checked', lambda: 'value.update(ppid=int(fields[1])' in outer and "identity['ppid'] == os.getpid()" in outer, structural=True)
check('strict current history census', lambda: '== 234' in outer and '== 16' in outer, structural=True)
check('late120second freshness', lambda: outer.index('validate_disposition(review, source_sha, h, datetime.datetime.now') < outer.index('runner = subprocess.Popen') and 'total_seconds() <= 120' in outer, structural=True)
check('outer job scope', lambda: "'ordinary_proof_or_audit'" in outer and "outcome['compiler_launch_authorized']=False" in outer, structural=True)
check('resource safety thresholds', lambda: recipe['minimum_headroom_bytes'] == 9 * 2 ** 30 and recipe['minimum_free_disk_bytes'] == 4 * 2 ** 30 and (recipe['policy']['rss_cap_bytes'] == 2 * 2 ** 30) and (recipe['policy']['reserve_bytes'] == 7 * 2 ** 30), structural=True)
check('all activation placeholders null', lambda: all((recipe[k] is None for k in ('actual_root_activation', 'actual_fresh_absence', 'actual_resources', 'actual_archive', 'actual_terminal_collection'))), structural=True)
check('complete finite runner input set', lambda: set(recipe['exact_input_sha256']) == {x['path'] for x in inventory.values() if x['kind'] == 'file'} | set(plan['extra_controls']) | {str(HERE / 'extra-controls.json')}, structural=True)
check('external legacy bytes omitted exactly', lambda: not set(ns['EXTERNAL']) & set(recipe['exact_input_sha256']), structural=True)
result = {'schema': 'hol_remaining100_success_preservation_source_pure_results_v1', 'counts': counts, 'total': sum(counts.values()), 'cases': labels, 'main_guard_runner_scanner_archive_executed': False, 'proof_acceptance': False, 'full_port_complete': False}
with Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-preservation-independent-v2/reproduced-worker-results.json').open('x') as f:
    json.dump(result, f, indent=2, sort_keys=True)
    f.write('\n')
print(json.dumps({k: result[k] for k in ('counts', 'total', 'main_guard_runner_scanner_archive_executed')}, sort_keys=True))
