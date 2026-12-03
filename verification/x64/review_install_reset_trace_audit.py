"""Read-only independent 5556 preaudit review. No compiler, kernel or Docker.
All targets are manual sources; this reviewer launches no compiler or generator.
"""
from pathlib import Path
import argparse, ast, collections, hashlib, importlib.util, json, re, subprocess, sys, tempfile

R = Path(__file__).resolve().parents[2]
N = R.parent / '.proof-native'
H = R / 'verification/x64/verify_checker_install_reset_trace_native.py'
P = R / 'verification/logs/x64-install-reset-trace-native-audit-proposal.json'
C = N / 'x64-install-reset-trace5556/checkpoint.json'
I = N / 'x64-install-reset-trace5556/modules.json'
TARGETS = ['AguaLInstallBranchTrace', 'AguaLInstallPinFrame', 'AguaLInstallStepGoTrace', 'AguaLIwReset', 'AguaCheckerIwReset', 'AguaLIwResetGraph', 'AguaLInstallResetTrace']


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
assert sha(H) == '44e696a2ab77943f5080f6ecc69f55379ea63ae4d35f00e312c211254d18c1db'
assert sha(P) == '35bd564ea468b49675d35cd92a944e11f316d0defab7b945863b352064d5a339'
assert sha(C) == '1e3c3488ca1909ca5864d3c862818516d709b411a6a2fdb85799fb66efd4608c'
assert sha(I) == '67a2b636d1c7982dd8dc0d20be2bb97dce7eb4342e5a232093e8776b3af44a47'
old_path = R / 'verification/x64/verify_checker_install_return_records_native_original_cap.py'
assert sha(old_path) == '0f32f75332bc06117d7f7165e8506332375247525576953fa8cea7928d6d1834'
old, new = old_path.read_text(), H.read_text()
of = {n.name:n for n in ast.parse(old).body if isinstance(n, ast.FunctionDef)}
nf = {n.name:n for n in ast.parse(new).body if isinstance(n, ast.FunctionDef)}
for name in ['digest', 'write', 'memory', 'runtime', 'check_pairs', 'check_files', 'review']:
    assert ast.dump(of[name]) == ast.dump(nf[name]), name
assert ast.dump(nf['audit']) == ast.dump(ast.parse(ast.get_source_segment(old, of['audit']).replace('5549', '5556')).body[0])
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
assert p['prior_pairs'] == p['dependency_pairs'] == 5549
assert p['audited_imported_pairs'] == m['imported_module_count'] == 0
assert m['imported_modules'] == {} and p['source_object_pairs'] == 5556
assert p['new_targets'] == list(m['targets']) == TARGETS
assert m['canonical_object_stores'][:9] == prior['canonical_object_stores']
all_names = set()
for store, count in zip(m['canonical_object_stores'], [5377,120,1,8,8,8,8,11,8,7]):
    directory = Path(store['directory'])
    names = set(store['pairs'])
    assert len(names) == count and not all_names.intersection(names)
    all_names |= names
    assert {f.stem for f in directory.glob('*.vo')} == names
    for name, pair in store['pairs'].items():
        for ext, key in [('.v','source_sha256'),('.vo','object_sha256')]:
            assert sha(directory / (name + ext)) == pair[key]
assert len(all_names) == 5556 and len(m['canonical_object_stores']) == 10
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
assert len(m['files']) == p['frozen_input_count'] == 4842
archive = json.loads((R / m['compilation']['attempt_archive']).read_text())
assert (len(archive['attempts']),len(archive['observations']),len(archive['helper_receipts'])) == (11,11,5)
limits={'seconds':45,'rss_kib':524288,'host_actually_free_kib':2097152,'host_memory_free_percentage':20,'sampling_seconds':0.05}
cohorts={};profiles={}
for item in archive['cohorts']:
    plan=json.loads(raw_checked(item['source_plan']));proposal=json.loads(raw_checked(item['proposal']));raw_checked(item['driver'])
    assert plan['helper_sha256']==item['driver']['sha256'] and plan['proposal_sha256']==item['proposal']['sha256']
    assert plan['modules']==item['targets'] and plan['resource_guards']==proposal['guards']==limits
    assert proposal['prior_pairs']==5549 and proposal['environment']==p['native_environment']
    terminal=json.loads(raw_checked(item['terminal']));assert terminal['cohort_or_compiler_matches']==[]
    cohorts[item['name']]=plan;profiles[item['driver']['sha256']]=limits
assert list(cohorts)==['install-retained-trace','install-reset-graph']
assert len(cohorts['install-retained-trace']['modules'])==3 and len(cohorts['install-reset-graph']['modules'])==4
assert cohorts['install-reset-graph']['local_dependencies_independently_audited'] is False
attempts,admissions=[],[];success,failures={},[]
base_compile=[str(Path(p['native_checker']['path']).with_name('coqc')),'-coqlib',str(N/'linux-coqlib')]
for directory in p['native_object_directories'][:9]:base_compile+=['-R',directory,'ConLeche']
for item in archive['attempts']:
    r=json.loads(raw_checked(item['receipt']));raw_checked(item['source']);raw_checked(item['log'])
    expected=base_compile.copy()
    if item['cohort']=='install-reset-graph':expected+=['-R',cohorts['install-retained-trace']['work_directory'],'ConLeche']
    expected+=['-R','.','ConLeche',r['module']+'.v']
    assert r['module'] in cohorts[item['cohort']]['modules'] and r['command']==expected
    assert r['environment']==p['native_environment'] and r['compiler_sha256']==sha(Path(expected[0]))
    assert r['guards']==limits and r['monitor_error'] is None and r['resource_stop'] is None
    assert r['peak_rss_kib']<=524288 and r['seconds']<=45
    assert r['minimum_host_actually_free_kib']>=2097152 and r['minimum_host_memory_free_percentage']>=20
    assert item['source']['sha256']==r['source_sha256'] and item['log']['sha256']==r['log_sha256']
    attempts.append((r['module'],r['source_sha256']))
    if r['exit_code']==0:
        assert r['module'] not in success;success[r['module']]={k:r[k]for k in ['source_sha256','object_sha256']}
    else:
        assert r['exit_code']==1;failures.append({'module':r['module'],'receipt_sha256':item['receipt']['sha256'],'source_sha256':r['source_sha256'],'log_sha256':r['log_sha256']})
for item in archive['observations']:
    o=json.loads(raw_checked(item));assert profiles[o['helper_sha256']]==o['unchanged_limits']==limits
    assert o['required_prelaunch_actually_free_kib']==2621440
    sample=o['memory_sample'];assert sample['host_actually_free_kib']==sample['page_size_bytes']*sample['free_pages']//1024
    assert o['captured_free_meets_floor'] and sample['host_actually_free_kib']>=2621440
    assert o['captured_percentage_meets_floor'] and sample['host_memory_free_percentage']>=20
    admissions.append((o['module'],o['source_sha256']))
assert collections.Counter(attempts)==collections.Counter(admissions)
assert success==m['targets'] and [f['module']for f in failures]==['AguaLInstallBranchTrace','AguaLInstallPinFrame','AguaLIwReset','AguaLIwResetGraph']
local=cohorts['install-reset-graph']['local_firstcheck_dependencies']
assert {n:{k:r[k]for k in ['source_sha256','object_sha256']}for n,r in local.items()}=={n:success[n]for n in TARGETS[:3]}
originals=json.loads((R/'verification/logs/x64-install-reset-trace-originals-and-proof-diff.json').read_text())
for item in originals['files'].values():raw_checked(item)
for item in archive['helper_receipts']:
    h=json.loads(raw_checked(item));assert h['actual_wait_completed'] and h['exit_code'] in [0,1]
    assert originals['files'][h['log']]['sha256']==h['log_sha256']
assert json.loads(raw_checked(archive['helper_receipts'][-1]))['exit_code']==0
initial=archive['root_initial_helper_terminal_report'];assert initial['session']==94583 and initial['exit_code']==1 and initial['actual_exit_reaped'] is True
strip=lambda text:re.sub(r'\bProof\..*?\bQed\.','Proof.Qed.',text,flags=re.S)
direct_imports={};changed=[]
for name in TARGETS:
    source=Path(m['canonical_object_stores'][-1]['directory'])/(name+'.v')
    plan=next(v for v in cohorts.values()if name in v['modules'])
    original=originals['files'][str(Path(plan['snapshot'])/(name+'.v'))]
    before,after=raw_checked(original),source.read_text();checks=originals['statement_checks'][name]
    assert checks['original_sha256']==original['sha256'] and checks['final_sha256']==sha(source)
    assert checks['nonproof_bytes_identical'] is True and strip(before)==strip(after)
    assert not re.search(r'\b(?:Admitted|admit|Axiom|Parameter|Unsafe)\b',after)
    if before!=after:changed.append(name)
    imports=[n for group in re.findall(r'From ConLeche Require Import\s+([^.]*)\.',after)for n in group.split()]
    assert set(imports)<=set(m['dependencies'])|set(TARGETS[:TARGETS.index(name)])
    direct_imports[name]=imports
assert changed==['AguaLInstallBranchTrace','AguaLInstallPinFrame','AguaLIwReset','AguaLIwResetGraph']
assert m['generated_target_modules']==[] and m['manual_target_modules']==TARGETS
assert p['guards']['rss_limit_kib']+p['guards']['host_actually_free_kib_floor']==3355443
report={'status':'Independent metadata review passed; kernel audit unlaunched','helper_sha256':sha(H),'proposal_sha256':sha(P),'candidate_sha256':sha(C),'inventory_sha256':sha(I),'prior_saved_commit':m['prior_saved_commit'],'prior_checkpoint_sha256':sha(prior_path),'exact_prior_pairs':5549,'new_imported_pairs':0,'fresh_targets':7,'total_pairs':5556,'frozen_inputs':4842,'library_count':703,'runtime_count':3705,'disjoint_stores':[{'directory':s['directory'],'pairs':len(s['pairs'])}for s in m['canonical_object_stores']],'prior_nine_stores_unchanged':True,'attempt_count':11,'ordinary_failure_count':4,'runtime_guard_stopped_attempts':0,'no_launch_stops':0,'successful_targets':success,'failures_preserved':failures,'admitted_sample_count':11,'raw_sample_count':11,'terminal_helper_receipts':5,'root_initial_helper_terminal_report':initial,'direct_imports':direct_imports,'generated_bindings':[],'manual_exact_binding':'AguaCheckerIwReset / original function0868','firstcheck_guard_profiles':[limits],'audit_monitor_finally_reap_ast_exact_to5549_except_message_marker':True,'exact_command':command,'prospective_kernel_guards':p['guards'],'local_firstcheck_dependencies_rechecked_as_fresh_targets':3,'scope':m['scope'],'full_port_complete':False}
args.output.write_text(json.dumps(report,indent=2)+'\n')
print('5556 independent preaudit metadata passed',sha(args.output))
