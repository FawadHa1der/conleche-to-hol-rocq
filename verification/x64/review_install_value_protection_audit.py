"""Read-only independent 5541 preaudit review. No compiler, kernel or Docker.
The generator writes only a fresh temporary source, compared then removed.
"""
from pathlib import Path
import argparse, ast, collections, hashlib, importlib.util, json, re, subprocess, sys, tempfile

R = Path(__file__).resolve().parents[2]
N = R.parent / '.proof-native'
H = R / 'verification/x64/verify_checker_install_value_protection_native.py'
P = R / 'verification/logs/x64-install-value-protection-native-audit-proposal.json'
C = N / 'x64-install-value-protection5541/checkpoint.json'
I = N / 'x64-install-value-protection5541/modules.json'
TARGETS = ['AguaLErecPreserved', 'AguaLErecProtectedIndex', 'AguaLErecProtection', 'AguaLErecProtectionCalls', 'AguaCheckerErecProtection', 'AguaLInstallValueCode', 'AguaLInstallValueGuard', 'AguaLInstallValueEntry', 'AguaLErecVgPool', 'AguaLInstallValueOwned', 'AguaCheckerInstallValueOwned']


def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def raw_checked(value):
    assert hashlib.sha256(value['raw_text'].encode()).hexdigest() == value['sha256']
    return value['raw_text']

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--output', type=Path, required=True)
args = parser.parse_args()
assert not args.output.exists()
assert sha(H) == '8572d79135d20be5a25730a04f7be6c24d935a2297ad44bc920af9488f769b1c'
assert sha(P) == '9faa155b72342d267df2537a1c5c99efe7053b413c31c913f943df4210a278bf'
assert sha(C) == '136fcf77e696655f1ac34b6ee233f618cd00d3346bb1fa66c5d58ea54de58929'
assert sha(I) == '0af2e3b0208de6d8966ce4a9c27ef3befde5e1f1d5c454f2af6ef882a17c8a43'
old_path = R / 'verification/x64/verify_checker_erec_record_fields_native.py'
assert sha(old_path) == 'ce208a50f5330377ac069bbb31aac94f2ecf5341e34979260f9fea6d7e760b69'
old, new = old_path.read_text(), H.read_text()
of = {n.name:n for n in ast.parse(old).body if isinstance(n, ast.FunctionDef)}
nf = {n.name:n for n in ast.parse(new).body if isinstance(n, ast.FunctionDef)}
for name in ['digest', 'write', 'memory', 'runtime', 'check_pairs', 'check_files', 'review']:
    assert ast.dump(of[name]) == ast.dump(nf[name]), name
assert ast.dump(nf['audit']) == ast.dump(ast.parse(ast.get_source_segment(old, of['audit']).replace('5530', '5541')).body[0])
spec = importlib.util.spec_from_file_location('selected_calls_audit_review_only', H)
helper = importlib.util.module_from_spec(spec)
spec.loader.exec_module(helper)
m, p = helper.review()
assert p['guards'] == {'rss_limit_kib':1258291, 'host_actually_free_kib_floor':2097152,
    'host_memory_free_percentage_floor':20, 'sampling_seconds':0.2, 'additional_time_limit_seconds':600}
assert p['native_environment']['OCAMLRUNPARAM'] == 'o=20'
assert m['full_port_complete'] is False and m['final_recursive_audit_required'] is True
prior_path = R / m['prior_checkpoint']
assert subprocess.check_output(['git', 'show', m['prior_saved_commit'] + ':' + m['prior_checkpoint']], cwd=R) == prior_path.read_bytes()
prior = json.loads(prior_path.read_text())
assert p['native_environment'] == prior['audit_environment']
assert p['prior_pairs'] == p['dependency_pairs'] == 5530
assert p['audited_imported_pairs'] == m['imported_module_count'] == 0
assert m['imported_modules'] == {} and p['source_object_pairs'] == 5541
assert p['new_targets'] == list(m['targets']) == TARGETS
assert m['canonical_object_stores'][:7] == prior['canonical_object_stores']
all_names = set()
for store, count in zip(m['canonical_object_stores'], [5377,120,1,8,8,8,8,11]):
    directory = Path(store['directory'])
    names = set(store['pairs'])
    assert len(names) == count and not all_names.intersection(names)
    all_names |= names
    assert {f.stem for f in directory.glob('*.vo')} == names
    for name, pair in store['pairs'].items():
        for ext, key in [('.v','source_sha256'),('.vo','object_sha256')]:
            assert sha(directory / (name + ext)) == pair[key]
assert len(all_names) == 5541 and len(m['canonical_object_stores']) == 8
assert [s['directory'] for s in m['canonical_object_stores']] == p['native_object_directories']
command = [p['native_checker']['path'], '-silent', '-o', '-coqlib', str(N / 'linux-coqlib')]
for directory in p['native_object_directories']:
    command += ['-R', directory, 'ConLeche']
command += m['recursively_rechecked_standard_roots']
for name in TARGETS:
    command += ['-norec', 'ConLeche.' + name]
assert p['command'] == command and '-admit' not in command
assert all(command.count('ConLeche.' + name) == 1 for name in TARGETS)
assert p['native_runtime_artifacts_verified'] == 3705 and p['byte_identical_linux_libraries'] == 703
assert len(m['files']) == p['frozen_input_count'] == 4747
archive = json.loads((R / m['compilation']['attempt_archive']).read_text())
assert (len(archive['attempts']),len(archive['observations']),len(archive['helper_receipts'])) == (19,19,9)
attempts, admissions = [], []
success, failures = {}, []
expected_compile = [str(Path(p['native_checker']['path']).with_name('coqc')), '-coqlib', str(N / 'linux-coqlib')]
for directory in p['native_object_directories'][:7]:
    expected_compile += ['-R',directory,'ConLeche']
expected_compile += ['-R','.','ConLeche']
for item in archive['attempts']:
    r = json.loads(raw_checked(item['receipt']))
    raw_checked(item['source']); raw_checked(item['log'])
    assert r['command'] == expected_compile + [r['module'] + '.v']
    assert r['environment'] == p['native_environment']
    assert r['compiler_sha256'] == sha(Path(expected_compile[0]))
    assert r['monitor_error'] is None
    assert r['peak_rss_kib'] <= 1258291
    assert r['resource_stop'] is None and r['seconds'] <= 45
    assert r['minimum_host_actually_free_kib'] >= 2097152 and r['minimum_host_memory_free_percentage'] >= 20
    attempts.append((r['module'], r['source_sha256']))
    if r['exit_code'] == 0:
        assert r['module'] not in success
        success[r['module']] = {k:r[k] for k in ['source_sha256','object_sha256']}
    else:
        assert r['exit_code'] == 1
        failures.append({'module':r['module'],'receipt_sha256':item['receipt']['sha256'],
                         'source_sha256':r['source_sha256'],'log_sha256':r['log_sha256'],'resource_stop':r['resource_stop']})
for raw in archive['observations']:
    o = json.loads(raw_checked(raw))
    assert o['required_prelaunch_actually_free_kib'] == 3355443
    assert o['captured_free_meets_floor'] and o['captured_percentage_meets_floor']
    admissions.append((o['module'],o['source_sha256']))
assert collections.Counter(attempts) == collections.Counter(admissions)
assert success == m['targets'] and len(failures) == 8
originals = json.loads((R / 'verification/logs/x64-install-value-protection-originals-and-proof-diff.json').read_text())
for raw in originals['files'].values():
    raw_checked(raw)
for raw in archive['helper_receipts']:
    h = json.loads(raw_checked(raw))
    assert h['actual_wait_completed'] and h['exit_code'] in [0,1]
    assert originals['files'][h['log']]['sha256'] == h['log_sha256']
assert json.loads(archive['helper_receipts'][-1]['raw_text'])['exit_code'] == 0
direct_imports = {}
for name in TARGETS:
    source = Path(m['canonical_object_stores'][-1]['directory']) / (name + '.v')
    imports = [n for group in re.findall(r'From ConLeche Require Import\s+([^.]*)\.', source.read_text()) for n in group.split()]
    assert set(imports) <= set(m['dependencies']) | set(TARGETS[:TARGETS.index(name)])
    direct_imports[name] = imports
generators = {
    'erec_install_frame_checker.py': ('bd168b3df072df736ba6805d0afd2e3247b281a264cc048230fdcdb5c6cac60c', 'AguaCheckerErecProtection'),
    'install_value_owned_checker.py': ('386d210e6a90ef0d60b93cbeb4012825dd6bfc84e984eb94f44adbe73590e890', 'AguaCheckerInstallValueOwned')}
for filename, (expected, module) in generators.items():
    generator = R / 'verification/x64' / filename
    assert sha(generator) == expected
    with tempfile.TemporaryDirectory(prefix='x64-install-value-protection-audit-generator-') as directory:
        subprocess.run([sys.executable, str(generator), directory], check=True, capture_output=True, text=True)
        assert sha(Path(directory)/(module+'.v')) == m['targets'][module]['source_sha256']

strip=lambda text:re.sub(r'\bProof\..*?\bQed\.', 'Proof.Qed.',text,flags=re.S)
plan=json.loads(archive['source_plan']['raw_text'])
approved = [
    ('verification/logs/x64-install-value-protection-integer-annotation-repair.json',
     'ac620edb23869c3458c3b1d300dc32ba3f326c7e5d2eec49d1d49b0782e52f82',
     'value<>W 129).', 'value<>W 129%Z).'),
    ('verification/logs/x64-install-value-protection-standard-integer-import-repair.json',
     '6ec40dc0e9ed56468b5693b5d76d515f30a3bf02652a7f2d1976d42fdda56900',
     'From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.',
     'From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.')]
for path, expected, _, _ in approved:
    assert sha(R / path) == expected == m['files'][path]
for name in TARGETS:
    original=originals['files'][str(Path(plan['snapshot'])/(name+'.v'))]
    finalsource=Path(m['canonical_object_stores'][-1]['directory'])/(name+'.v')
    before, after = raw_checked(original), finalsource.read_text()
    checks = originals['statement_checks'][name]
    assert checks['original_sha256'] == original['sha256'] and checks['final_sha256'] == sha(finalsource)
    assert checks['nonproof_bytes_identical'] == (strip(before) == strip(after))
    assert checks['nonproof_identical_after_explicit_approved_normalization'] is True
    if name == 'AguaLErecProtection':
        assert checks['nonproof_bytes_identical'] is False and len(checks['normalizations']) == 2
        for (path, expected, old, new), item in zip(approved, checks['normalizations']):
            assert item['sha256'] == expected and item['replacement'] == [old, new]
            assert Path(item['packet']).name == Path(path).name
            assert before.count(old) == 1 and after.count(new) == 1
            before = before.replace(old, new)
    else:
        assert checks['normalizations'] == [] and checks['nonproof_bytes_identical'] is True
    assert strip(before) == strip(after)
assert [f['module'] for f in failures] == ['AguaLErecPreserved','AguaLErecProtectedIndex',
    'AguaLErecProtection','AguaLErecProtection','AguaLInstallValueGuard','AguaLInstallValueGuard',
    'AguaLInstallValueEntry','AguaLErecVgPool']
assert sum(f['resource_stop'] is not None for f in failures) == 0
assert sum(f['resource_stop'] is None for f in failures) == 8
repair_reviews = {path:expected for path,expected in m['files'].items()
    if path.startswith('verification/logs/x64-install-value-protection-')
    and path.endswith(('root-review.json','root-source-review.json'))}
assert len(repair_reviews) == 4
# The final independent review arrived after prepare; bind it here as additive
# preaudit evidence, without changing the frozen helper/candidate/proposal.
final_review_path = R/'verification/logs/x64-install-value-protection-final-root-review.json'
assert sha(final_review_path) == '7c3f3077fb54cb7c36198952ee2ca74dc4dfe3db9b9e73793d955d6ba5b49078'
final_review = json.loads(final_review_path.read_text())
assert final_review['diff_sha256'] == m['files']['verification/logs/x64-install-value-protection-final-source.diff']
assert final_review['originals_sha256'] == m['files']['verification/logs/x64-install-value-protection-originals-and-proof-diff.json']
assert final_review['attempts_sha256'] == m['compilation']['attempt_archive_sha256']
assert {n:{k:r[k] for k in ['source_sha256','object_sha256']} for n,r in final_review['modules'].items()} == m['targets']
assert (final_review['firstcheck_passes'],final_review['ordinary_failures'],final_review['helpers_terminal_receipts']) == (11,8,9)
assert final_review['all_limits_unchanged'] and final_review['full_port_complete'] is False

report = {'status':'Independent metadata review passed; kernel audit unlaunched',
    'helper_sha256':sha(H),'proposal_sha256':sha(P),'candidate_sha256':sha(C),'inventory_sha256':sha(I),
    'prior_saved_commit':m['prior_saved_commit'],'prior_checkpoint_sha256':sha(prior_path),
    'exact_prior_pairs':5530,'new_imported_pairs':0,'fresh_targets':11,'total_pairs':5541,
    'frozen_inputs':4747,'library_count':703,'runtime_count':3705,
    'disjoint_stores':[{'directory':s['directory'],'pairs':len(s['pairs'])} for s in m['canonical_object_stores']],
    'prior_seven_stores_unchanged':True,'attempt_count':19,'ordinary_failure_count':8,'intentional_diagnostic_failure_count':0,'guard_stopped_attempts':0,'no_launch_stops':0,
    'successful_targets':success,'failures_preserved':failures,'admitted_sample_count':19,'terminal_helper_receipts':9,
    'direct_imports':direct_imports,'generated_binding_reproduced':True,'root_source_and_repair_reviews':repair_reviews,
    'additive_final_source_root_review':{'path':str(final_review_path.relative_to(R)),'sha256':sha(final_review_path)},
    'approved_elaboration_exceptions':[{'path':a[0],'sha256':a[1]} for a in approved],
    'audit_monitor_finally_reap_ast_exact_to5530_except_message_marker':True,
    'exact_command':command,'unchanged_guards':p['guards'],'scope':m['scope'],'full_port_complete':False}
args.output.write_text(json.dumps(report,indent=2) + '\n')
print('5541 independent preaudit metadata passed',sha(args.output))
