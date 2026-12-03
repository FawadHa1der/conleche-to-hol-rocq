"""Read-only independent 5530 preaudit review. No compiler, kernel or Docker.
The generator writes only a fresh temporary source, compared then removed.
"""
from pathlib import Path
import argparse, ast, collections, hashlib, importlib.util, json, re, subprocess, sys, tempfile

R = Path(__file__).resolve().parents[2]
N = R.parent / '.proof-native'
H = R / 'verification/x64/verify_checker_erec_record_fields_native.py'
P = R / 'verification/logs/x64-erec-record-fields-native-audit-proposal.json'
C = N / 'x64-erec-record-fields5530/checkpoint.json'
I = N / 'x64-erec-record-fields5530/modules.json'
TARGETS = ['AguaLErecCiWrites', 'AguaLErecCiFrame', 'AguaLErecCiMeaning', 'AguaCheckerErecCiMeaning', 'AguaLErecVgWrites', 'AguaLErecVgReadback', 'AguaLErecVgMeaning', 'AguaCheckerErecVgMeaning']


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
assert sha(H) == 'ce208a50f5330377ac069bbb31aac94f2ecf5341e34979260f9fea6d7e760b69'
assert sha(P) == 'b213317522bb994f35687bf92176c22118abded111cf01cf3d694701cd76c25e'
assert sha(C) == 'eb27c9cc69f7eb77eedcd546adbc52ec843330a861532d59401e4aa711b4ee61'
assert sha(I) == '05f85cce11ff64407f3cd12a9354759f6e7fb710d5324b5eaba1039c521f0f2e'
old_path = R / 'verification/x64/verify_checker_erec_enclosing_native.py'
assert sha(old_path) == '71deb1ba161d8582e2f42edb28cfdd5dd2c352adc7f1b3825f564d68624f91a9'
old, new = old_path.read_text(), H.read_text()
of = {n.name:n for n in ast.parse(old).body if isinstance(n, ast.FunctionDef)}
nf = {n.name:n for n in ast.parse(new).body if isinstance(n, ast.FunctionDef)}
for name in ['digest', 'write', 'memory', 'runtime', 'check_pairs', 'check_files', 'review']:
    assert ast.dump(of[name]) == ast.dump(nf[name]), name
assert ast.dump(nf['audit']) == ast.dump(ast.parse(ast.get_source_segment(old, of['audit']).replace('5522', '5530')).body[0])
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
assert p['prior_pairs'] == p['dependency_pairs'] == 5522
assert p['audited_imported_pairs'] == m['imported_module_count'] == 0
assert m['imported_modules'] == {} and p['source_object_pairs'] == 5530
assert p['new_targets'] == list(m['targets']) == TARGETS
assert m['canonical_object_stores'][:6] == prior['canonical_object_stores']
all_names = set()
for store, count in zip(m['canonical_object_stores'], [5377,120,1,8,8,8,8]):
    directory = Path(store['directory'])
    names = set(store['pairs'])
    assert len(names) == count and not all_names.intersection(names)
    all_names |= names
    assert {f.stem for f in directory.glob('*.vo')} == names
    for name, pair in store['pairs'].items():
        for ext, key in [('.v','source_sha256'),('.vo','object_sha256')]:
            assert sha(directory / (name + ext)) == pair[key]
assert len(all_names) == 5530 and len(m['canonical_object_stores']) == 7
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
assert len(m['files']) == p['frozen_input_count'] == 4696
archive = json.loads((R / m['compilation']['attempt_archive']).read_text())
assert (len(archive['attempts']),len(archive['observations']),len(archive['helper_receipts'])) == (10,10,3)
attempts, admissions = [], []
success, failures = {}, []
expected_compile = [str(Path(p['native_checker']['path']).with_name('coqc')), '-coqlib', str(N / 'linux-coqlib')]
for directory in p['native_object_directories'][:6]:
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
assert success == m['targets'] and len(failures) == 2
originals = json.loads((R / 'verification/logs/x64-erec-record-fields-originals-and-proof-diff.json').read_text())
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
generator=R/'verification/x64/erec_record_fields_checker.py'
assert sha(generator)=='7258253d54706545361e68918efeddf1ba0da124d53af4a0cdd70d898f7dafd9'
with tempfile.TemporaryDirectory(prefix='x64-erec-record-fields-audit-generator-') as directory:
    subprocess.run([sys.executable,str(generator),directory],check=True,capture_output=True,text=True)
    for module in ['AguaCheckerErecCiMeaning','AguaCheckerErecVgMeaning']:
        assert sha(Path(directory)/(module+'.v'))==m['targets'][module]['source_sha256']

strip=lambda text:re.sub(r'\bProof\..*?\bQed\.', 'Proof.Qed.',text,flags=re.S)
plan=json.loads(archive['source_plan']['raw_text'])
for name in TARGETS:
    original=originals['files'][str(Path(plan['snapshot'])/(name+'.v'))]
    finalsource=Path(m['canonical_object_stores'][-1]['directory'])/(name+'.v')
    assert strip(raw_checked(original))==strip(finalsource.read_text())
    assert originals['statement_checks'][name]=={'original_sha256':original['sha256'],'final_sha256':sha(finalsource),'nonproof_bytes_identical':True}
assert sum(f['resource_stop'] is not None for f in failures)==0
assert sum(f['resource_stop'] is None for f in failures)==2
repair_reviews={path:expected for path,expected in m['files'].items()
    if path.startswith('verification/logs/x64-erec-record-fields-') and path.endswith(('root-review.json','root-source-review-v1.json'))}
assert len(repair_reviews)==3

report = {'status':'Independent metadata review passed; kernel audit unlaunched',
    'helper_sha256':sha(H),'proposal_sha256':sha(P),'candidate_sha256':sha(C),'inventory_sha256':sha(I),
    'prior_saved_commit':m['prior_saved_commit'],'prior_checkpoint_sha256':sha(prior_path),
    'exact_prior_pairs':5522,'new_imported_pairs':0,'fresh_targets':8,'total_pairs':5530,
    'frozen_inputs':4696,'library_count':703,'runtime_count':3705,
    'disjoint_stores':[{'directory':s['directory'],'pairs':len(s['pairs'])} for s in m['canonical_object_stores']],
    'prior_six_stores_unchanged':True,'attempt_count':10,'ordinary_failure_count':2,'intentional_diagnostic_failure_count':0,'guard_stopped_attempts':0,'no_launch_stops':0,
    'successful_targets':success,'failures_preserved':failures,'admitted_sample_count':10,'terminal_helper_receipts':3,
    'direct_imports':direct_imports,'generated_binding_reproduced':True,'root_source_and_repair_reviews':repair_reviews,
    'audit_monitor_finally_reap_ast_exact_to5522_except_message_marker':True,
    'exact_command':command,'unchanged_guards':p['guards'],'scope':m['scope'],'full_port_complete':False}
args.output.write_text(json.dumps(report,indent=2) + '\n')
print('5530 independent preaudit metadata passed',sha(args.output))
