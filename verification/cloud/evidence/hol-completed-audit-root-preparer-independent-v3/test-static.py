"""AST/source checks only. Never imports or executes the preparer or loader."""
import ast
import hashlib
import json
from pathlib import Path

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
P = C / 'evidence/hol-completed-audit-root-preparer-source-v3'
helper = C / 'evidence/prepare-hol-completed-audit-root-v3.py'
loader = C / 'evidence/prepare-hol-completed-audit-root-v3-loader.py'
source = helper.read_bytes(); tree = ast.parse(source)
loader_source = loader.read_bytes(); loader_tree = ast.parse(loader_source)
old = (P / 'preserved-prepare-hol-completed-audit-root-v2.py').read_bytes()
old_loader_tree = ast.parse((P / 'preserved-prepare-hol-completed-audit-root-v2-loader.py').read_bytes())
checks = []
def check(name, value):
    checks.append({'name': name, 'passed': bool(value)})
    assert value, name
def assignments(t):
    return {n.targets[0].id: n.value for n in t.body if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name)}
def function(t, name):
    return next(n for n in t.body if isinstance(n, (ast.FunctionDef, ast.ClassDef)) and n.name == name)
def assigned_dict(t, name):
    return next(n.value for n in ast.walk(t) if isinstance(n, ast.Assign)
                and any(isinstance(target, ast.Name) and target.id == name for target in n.targets)
                and isinstance(n.value, ast.Dict))
def keys(node):
    return {ast.literal_eval(k) for k in node.keys}
values = assignments(tree); loader_values = assignments(loader_tree)
check('preserved V2 source hash', hashlib.sha256(old).hexdigest() == 'daede7a698f873ac4685429585fa003a83de7842c07c185809f324b30984ea60')
for key, path in [('GUARD_SHA', C / 'evidence/guard-hol-remaining100-completed-audit-v3.py'),
                  ('RECIPE_SHA', C / 'hol-remaining100-completed-audit-launch-recipe-v3.json'),
                  ('OUTER_LOADER_SHA', C / 'evidence/hol-remaining100-completed-audit-outer-source-v2/outer-exact-buffer-loader.py')]:
    check('fixed source pin ' + key, ast.literal_eval(values[key]) == hashlib.sha256(path.read_bytes()).hexdigest())
check('no literal review/certificate hashes', not {'SOURCE_REVIEW_SHA', 'CERT_SHA', 'OUTER_REVIEW_SHA'} & set(values))
text = source.decode('utf-8'); rendered = ast.unparse(tree)
check('new fixed review/certificate paths', all(path in text for path in (
    'hol-remaining100-completed-audit-root-source-review-v3.json',
    'hol-remaining100-completed-audit-outer-root-source-review-v2.json',
    'hol-remaining100-reconnect-v2/root-recovered-session.json')))
check('three root CLI descriptor pairs', "('guard-review', 'outer-review', 'recovery-certificate')" in rendered
      and "parser.add_argument('--' + name + '-sha256', required=True)" in rendered)
check('no stale no-later/fixed230 assumptions', "later_jobs'] == []" not in text and 'exact230' not in text and 'len(leaders) == 230' not in text)
check('exact known failed collection/receipt lower bound', ast.literal_eval(assigned_dict(tree, 'FAILED_RECEIPT').values[1]) == 'bb57155e92d574ea272015e2c90c6578989f5ab3f095dff1a4854f1a50e87f97')
main = function(tree, 'main'); main_text = ast.unparse(main)
check('guard recovery context supplies full leader union', "context = functions['validate_recovery'](snapshot, certificate, plan, same, strict_json)" in main_text)
check('dynamic124106later count', "124 + 106 + later['later_receipt_count']" in main_text
      and "sum((len(job['receipt_refs']) for job in certificate['later_jobs']))" in main_text)
check('exact certificate PID list bound', "same(known, certificate['all_known_launcher_pids'])" in main_text)
check('activation17 exact', keys(assigned_dict(main, 'activation')) == set('schema issuer one_shot serial_slot_assigned all_jobs_since_recovery_listed issued_utc recipe guard root_source_review recovery_certificate baseline_activation producer_plan fresh_absence resource_policy report proof_acceptance full_port_complete'.split()))
check('binder8 exact', keys(assigned_dict(main, 'bindings')) == set('root_activation root_recovery_certificate root_source_review independent_recovery_review producer_result producer_ledger ordered_receipt_refs late_bound_input_pins'.split()))
check('tool request4 exact', keys(assigned_dict(main, 'request')) == {'cmd', 'workdir', 'yield_time_ms', 'max_output_tokens'})
check('exact shell quoting', "'cmd': shlex.join(argv)" in main_text)
check('resource policy unchanged', ast.literal_eval(values['POLICY']) == {'timeout_seconds':3600, 'rss_cap_bytes':2147483648, 'reserve_bytes':7516192768, 'sampling_seconds':0.1})
check('resource floor unchanged', "memory['effective_headroom_bytes'] >= 9 * 1024 ** 3" in main_text and 'disk.free >= 4 * 1024 ** 3' in main_text)
check('all executable buffers before fresh memory', main_text.index('binder_bytes = read(') < main_text.index("memory = namespace['memory_sample']()")
      and main_text.index('loader = read(OUTER_LOADER, OUTER_LOADER_SHA)') < main_text.index("memory = namespace['memory_sample']()"))
check('finite recheck before resource scan activation', main_text.rindex('snapshot.finish()') < main_text.index("memory = namespace['memory_sample']()")
      < main_text.index("absence = functions['scan_groups'](leaders)") < main_text.index('activation = {'))
check('no child dispatch imports', all(not isinstance(n, ast.Import) or all(alias.name != 'subprocess' for alias in n.names) for n in tree.body))
calls = [n for n in ast.walk(tree) if isinstance(n, ast.Call)]
check('no child/process launch APIs', not any(isinstance(n.func, ast.Attribute) and n.func.attr in
      ('Popen', 'system', 'run', 'spawn', 'execv', 'execve', 'execl', 'kill', 'fork') for n in calls))
check('exclusive writes', "open('xb')" in ast.unparse(function(tree, 'write')))
check('fresh preparation and actual generation checks', "not os.path.lexists(OUT)" in main_text
      and "(recipe['audit_directory'], recipe['outer_evidence_directory'], recipe['job_evidence'])" in main_text)
check('JSON cap and streaming leaves', '64 * 1024 ** 2' in ast.unparse(function(tree, 'FiniteMetadata'))
      and 'os.read(fd, 1024 * 1024)' in ast.unparse(function(tree, 'FiniteMetadata')))
check('explicit later receipt input/output maps', "snapshot.merge(receipt['inputs'])" in rendered
      and "snapshot.merge(receipt.get('outputs', {}))" in rendered)
check('explicit later local evidence captured', "snapshot.add(attempt / name, sha)" in rendered)
check('named metadata/source pin maps merged', all(name in ast.unparse(function(tree, 'nested_control_maps'))
      for name in ('checked_files', 'input_refs', 'input_pins', 'late_bound_input_pins', 'expected_input_sha256')))
check('no indiscriminate JSON input-map traversal', "path.suffix == '.json' and path.is_relative_to(CLOUD)" in rendered
      and "str(path) in stop" in rendered and 'visited.add(str(path))' in rendered)
check('known PID refusal evidence preserved', 'hol_completed_audit_known_control_refusal_v3' in text)
check('helper source loader hash exact', ast.literal_eval(loader_values['TARGET_SHA']) == hashlib.sha256(source).hexdigest())
check('loader nofollow reader unchanged', ast.dump(function(loader_tree, 'regular_bytes'), include_attributes=False)
      == ast.dump(function(old_loader_tree, 'regular_bytes'), include_attributes=False))
loader_text = ast.unparse(loader_tree)
check('loader same retained helper buffer', "content = regular_bytes(TARGET, TARGET_SHA)" in loader_text
      and "compile(content, str(TARGET), 'exec', dont_inherit=True, optimize=0)" in loader_text)
check('loader argument buffer bound', "sys.orig_argv[1:4] == ['-I', '-B', '-c']" in loader_text
      and "hashlib.sha256(sys.orig_argv[4].encode('utf-8')).hexdigest()" in loader_text
      and "regular_bytes(loader_ref['path'], loader_ref['sha256'])" in loader_text)
check('loader supplies both checked descriptors', "'_PREPARER_LOADER_REF': loader_ref" in loader_text
      and "'_OUTER_CHECKED_REF'" in loader_text and "'_READ_CHECKED': regular_bytes" in loader_text)
result = {'schema':'hol_completed_audit_root_preparer_v3_static_checks_v1', 'source_sha256':hashlib.sha256(source).hexdigest(),
          'loader_sha256':hashlib.sha256(loader_source).hexdigest(), 'checks':checks, 'passed':len(checks),
          'helper_loader_guard_or_runtime_function_executed':False, 'actual_artifact_process_resource_reads':False,
          'proof_acceptance':False, 'full_port_complete':False}
with (C / 'evidence/hol-completed-audit-root-preparer-independent-v3/reproduced-static-result.json').open('x') as stream:
    json.dump(result, stream, indent=2, sort_keys=True); stream.write('\n')
print(json.dumps({key:result[key] for key in ('passed','source_sha256','loader_sha256')}))
