"""Read-only independent 5549 preaudit review. No compiler, kernel or Docker.
All targets are manual sources; this reviewer launches no compiler or generator.
"""
from pathlib import Path
import argparse, ast, collections, hashlib, importlib.util, json, re, subprocess, sys, tempfile

R = Path(__file__).resolve().parents[2]
N = R.parent / '.proof-native'
H = R / 'verification/x64/verify_checker_install_return_records_native_original_cap.py'
P = R / 'verification/logs/x64-install-return-records-native-audit-original-cap-proposal.json'
C = N / 'x64-install-return-records5549/checkpoint.json'
I = N / 'x64-install-return-records5549/modules.json'
TARGETS = ['AguaLErecStoredFields', 'AguaLErecCiPool', 'AguaLErecCiReadback', 'AguaLErecVgRecordReadback', 'AguaLInstallValueRecordReadback', 'AguaLConcreteInstallValueRecords', 'AguaLInstallDispatchRecords', 'AguaLInstallStepGoRecords']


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
assert sha(H) == '0f32f75332bc06117d7f7165e8506332375247525576953fa8cea7928d6d1834'
assert sha(P) == '5b8c7060a510d701ee3eeee80fa804ea1e3e90675b0b2578ad2537536a119497'
assert sha(C) == '6c688fbacd9c55c6f874c968d12f2d69ac3bbba9bb5c51cf60c7fd5004656871'
assert sha(I) == 'd7b0bbda99b016e1c04ff59603f0c789b94db66bb4f03b94ce174e688cf6871c'
old_path = R / 'verification/x64/verify_checker_install_value_protection_native.py'
assert sha(old_path) == '8572d79135d20be5a25730a04f7be6c24d935a2297ad44bc920af9488f769b1c'
old, new = old_path.read_text(), H.read_text()
of = {n.name:n for n in ast.parse(old).body if isinstance(n, ast.FunctionDef)}
nf = {n.name:n for n in ast.parse(new).body if isinstance(n, ast.FunctionDef)}
for name in ['digest', 'write', 'memory', 'runtime', 'check_pairs', 'check_files', 'review']:
    assert ast.dump(of[name]) == ast.dump(nf[name]), name
assert ast.dump(nf['audit']) == ast.dump(ast.parse(ast.get_source_segment(old, of['audit']).replace('5541', '5549')).body[0])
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
assert p['prior_pairs'] == p['dependency_pairs'] == 5541
assert p['audited_imported_pairs'] == m['imported_module_count'] == 0
assert m['imported_modules'] == {} and p['source_object_pairs'] == 5549
assert p['new_targets'] == list(m['targets']) == TARGETS
assert m['canonical_object_stores'][:8] == prior['canonical_object_stores']
all_names = set()
for store, count in zip(m['canonical_object_stores'], [5377,120,1,8,8,8,8,11,8]):
    directory = Path(store['directory'])
    names = set(store['pairs'])
    assert len(names) == count and not all_names.intersection(names)
    all_names |= names
    assert {f.stem for f in directory.glob('*.vo')} == names
    for name, pair in store['pairs'].items():
        for ext, key in [('.v','source_sha256'),('.vo','object_sha256')]:
            assert sha(directory / (name + ext)) == pair[key]
assert len(all_names) == 5549 and len(m['canonical_object_stores']) == 9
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
assert len(m['files']) == p['frozen_input_count'] == 4792
archive = json.loads((R / m['compilation']['attempt_archive']).read_text())
assert (len(archive['attempts']),len(archive['observations']),len(archive['helper_receipts'])) == (12,13,6)
old_limits={'seconds':45,'rss_kib':1258291,'host_actually_free_kib':2097152,'host_memory_free_percentage':20,'sampling_seconds':0.05}
new_limits=dict(old_limits,rss_kib=524288)
old_driver=raw_checked(archive['driver']);new_driver=raw_checked(archive['tighter_driver'])
assert old_driver.count("'rss_kib': 1258291")==1 and old_driver.replace("'rss_kib': 1258291","'rss_kib': 524288")==new_driver
profiles={archive['driver']['sha256']:old_limits,archive['tighter_driver']['sha256']:new_limits}
attempts,admissions,rejected=[],[],[]
success,failures={},[]
expected_compile=[str(Path(p['native_checker']['path']).with_name('coqc')),'-coqlib',str(N/'linux-coqlib')]
for directory in p['native_object_directories'][:8]:expected_compile+=['-R',directory,'ConLeche']
expected_compile+=['-R','.','ConLeche']
for item in archive['attempts']:
    r=json.loads(raw_checked(item['receipt']));raw_checked(item['source']);raw_checked(item['log'])
    assert r['command']==expected_compile+[r['module']+'.v']
    assert r['environment']==p['native_environment'] and r['compiler_sha256']==sha(Path(expected_compile[0]))
    assert r['guards'] in [old_limits,new_limits]
    assert r['monitor_error'] is None and r['resource_stop'] is None
    assert r['peak_rss_kib']<=r['guards']['rss_kib'] and r['seconds']<=45
    assert r['minimum_host_actually_free_kib']>=2097152 and r['minimum_host_memory_free_percentage']>=20
    attempts.append((r['module'],r['source_sha256'],r['guards']['rss_kib']))
    if r['exit_code']==0:
        assert r['module'] not in success
        success[r['module']]={k:r[k] for k in ['source_sha256','object_sha256']}
    else:
        assert r['exit_code']==1
        failures.append({'module':r['module'],'receipt_sha256':item['receipt']['sha256'],'source_sha256':r['source_sha256'],'log_sha256':r['log_sha256']})
for item in archive['observations']:
    o=json.loads(raw_checked(item));limits=profiles[o['helper_sha256']]
    assert o['unchanged_limits']==limits and o['required_prelaunch_actually_free_kib']==limits['rss_kib']+2097152
    sample=o['memory_sample']
    assert sample['host_actually_free_kib']==sample['page_size_bytes']*sample['free_pages']//1024
    assert o['captured_free_meets_floor']==(sample['host_actually_free_kib']>=o['required_prelaunch_actually_free_kib'])
    assert o['captured_percentage_meets_floor']==(sample['host_memory_free_percentage']>=20)
    assert o['captured_percentage_meets_floor']
    if o['captured_free_meets_floor']:admissions.append((o['module'],o['source_sha256'],limits['rss_kib']))
    else:rejected.append(item)
assert collections.Counter(attempts)==collections.Counter(admissions)
assert success==m['targets'] and len(failures)==4 and len(rejected)==1
assert [f['module'] for f in failures]==['AguaLErecStoredFields','AguaLErecStoredFields','AguaLInstallDispatchRecords','AguaLInstallStepGoRecords']
assert collections.Counter(x[2] for x in attempts)=={1258291:9,524288:3}
stop=json.loads(raw_checked(archive['no_launch_stop']));raw_checked(archive['prelaunch_only_source'])
assert archive['no_launch_stop']['sha256']=='5661d5b474e1b4db89e3d57602125d687eda481ecf0d8b79022a5cec74dc8178'
assert stop['observation_sha256']==rejected[0]['sha256'] and stop['source_sha256']==archive['prelaunch_only_source']['sha256']
assert stop['helper_pid_absence']['exit']==1 and not stop['helper_pid_absence']['stdout']
originals=json.loads((R/'verification/logs/x64-install-return-records-originals-and-proof-diff.json').read_text())
for item in originals['files'].values():raw_checked(item)
for item in archive['helper_receipts']:
    h=json.loads(raw_checked(item));assert h['actual_wait_completed'] and h['exit_code'] in [0,1]
    assert originals['files'][h['log']]['sha256']==h['log_sha256']
assert json.loads(raw_checked(archive['helper_receipts'][-1]))['exit_code']==0
assert archive['helper_receipts'][3]['sha256']==stop['helper_terminal_sha256']
assert json.loads(raw_checked(archive['helper_receipts'][3]))['exit_code']==1
plan=json.loads(raw_checked(archive['source_plan']))
strip=lambda text:re.sub(r'\bProof\..*?\bQed\.','Proof.Qed.',text,flags=re.S)
direct_imports={};changed=[]
for name in TARGETS:
    source=Path(m['canonical_object_stores'][-1]['directory'])/(name+'.v')
    original=originals['files'][str(Path(plan['snapshot'])/(name+'.v'))]
    before,after=raw_checked(original),source.read_text()
    checks=originals['statement_checks'][name]
    assert checks['original_sha256']==original['sha256'] and checks['final_sha256']==sha(source)
    assert checks['nonproof_bytes_identical'] is True and strip(before)==strip(after)
    assert not re.search(r'\b(?:Admitted|admit|Axiom|Parameter|Unsafe)\b',after)
    if before!=after:changed.append(name)
    imports=[n for group in re.findall(r'From ConLeche Require Import\s+([^.]*)\.',after) for n in group.split()]
    assert set(imports)<=set(m['dependencies'])|set(TARGETS[:TARGETS.index(name)])
    direct_imports[name]=imports
assert changed==['AguaLErecStoredFields','AguaLInstallDispatchRecords','AguaLInstallStepGoRecords']
assert m['generated_target_modules']==[] and m['manual_target_modules']==TARGETS
final_review_path=R/'verification/logs/x64-install-return-records-final-root-review.json'
assert sha(final_review_path)=='79d574a94708a6aa175674e3b5892072ea5d571c5fca606a8ec28d1736bef40f'
final_review=json.loads(final_review_path.read_text())
assert final_review['final_diff_sha256']==m['files']['verification/logs/x64-install-return-records-final-source.diff']
assert {n:{k:r[k] for k in ['source_sha256','object_sha256']} for n,r in final_review['successful_pairs'].items()}==m['targets']
assert (final_review['passes'],final_review['ordinary_failures'],final_review['prelaunch_stops'],final_review['terminal_helpers'])==(8,4,1,6)
assessment=json.loads((R/'verification/logs/x64-install-return-records-kernel-memory-assessment.json').read_text())
reference_peaks=[]
for item in assessment['reference_kernel_receipts']:
    q=json.loads(raw_checked(item));assert sha(Path(item['path']))==item['sha256'];assert q['audit']['exit_code']==0 and q['audit']['all_four_assumption_categories_empty']
    assert q['audit']['peak_rss_kib']==item['peak_rss_kib'];reference_peaks.append(item['peak_rss_kib'])
assert reference_peaks==[185888,201024] and assessment['prospective_kernel_rss_cap_kib']==524288 and p['guards']['rss_limit_kib']==1258291
assert p['guards']['rss_limit_kib']+p['guards']['host_actually_free_kib_floor']==3355443
lineage_path=R/'verification/logs/x64-install-return-records-kernel-original-cap-lineage.json'
assert sha(lineage_path)=='efafbe1ab72789118693bec728b645d2fe5bb925fc9d7a647c21cb4de5ae04b8'
lineage=json.loads(lineage_path.read_text())
for field in ['old_helper','new_helper','old_proposal','new_proposal','helper_diff','terminal_evidence']:
    assert sha(R/lineage[field])==lineage[field+'_sha256']
old_helper=(R/lineage['old_helper']).read_text();new_helper=H.read_text()
expected=old_helper
for a,b in lineage['exact_helper_changes']:
    assert expected.count(a)==1;expected=expected.replace(a,b)
assert expected==new_helper
old_functions={f.name:ast.dump(f,include_attributes=False) for f in ast.parse(old_helper).body if isinstance(f,ast.FunctionDef)}
new_functions={f.name:ast.dump(f,include_attributes=False) for f in ast.parse(new_helper).body if isinstance(f,ast.FunctionDef)}
assert old_functions==new_functions
old_proposal=json.loads((R/lineage['old_proposal']).read_text())
expected=dict(old_proposal);expected.pop('preparation_host_memory')
expected['guards']=dict(old_proposal['guards'],rss_limit_kib=1258291)
expected['helper_path']=str(H.relative_to(R));expected['helper_sha256']=sha(H)
assert {k:v for k,v in p.items() if k!='preparation_host_memory'}==expected
assert lineage['candidate_sha256']==sha(C) and lineage['inventory_sha256']==sha(I)
assert lineage['kernel_guard_delta']=={'old':old_proposal['guards'],'new':p['guards']}
assert lineage['prelaunch_actual_free_kib']==3355443
assert lineage['successful_firstcheck_guard_profiles_unchanged'] is True
failed_raw=R/'verification/logs/x64-install-return-records-native-kernel-stopped1.json'
failed_log=R/'verification/logs/x64-install-return-records-native-kernel-stopped1.log'
assert sha(failed_raw)==lineage['stopped_receipt_sha256']=='cac8ecc4b04003fb4271bb60592af38f3b4af62231bb9527937bcf91458e39ea'
assert sha(failed_log)==lineage['stopped_log_sha256']=='df756f59cae639f031ce9acd5cec150fa41f21bc236580c99cf13d96936edbdc'
failed=json.loads(failed_raw.read_text());audit=failed['audit']
assert failed['audit_pending'] and audit['exit_code']==-15 and audit['monitor_error'] is None
assert audit['resource_stop']['rss_kib']==524896>failed['audit_guards']['rss_limit_kib']==524288
assert audit['all_four_assumption_categories_empty'] is False
assert failed['targets']==m['targets'] and failed['dependencies']==m['dependencies'] and failed['canonical_object_stores']==m['canonical_object_stores']
assert failed['audit_environment']==p['native_environment'] and failed['audit_checker']==p['native_checker']
assert failed['preserved_pending_candidate_manifest_sha256']==sha(C)
assert failed['native_audit_proposal_sha256']==sha(R/lineage['old_proposal'])
assert audit['command']==p['command'] and audit['kernel_log_sha256']==sha(failed_log)
terminal=json.loads((R/lineage['terminal_evidence']).read_text())
assert terminal['root_reported_actual_exit_reap'] and terminal['root_reported_helper_exit']==1
assert terminal['local_post_handoff_kernel_process_observation']['matching_processes']==[]
assert terminal['raw_receipt_sha256']==sha(failed_raw) and terminal['raw_log_sha256']==sha(failed_log)
assert not Path(lineage['next_kernel_log']).exists() and not Path(lineage['next_kernel_receipt']).exists()
assert lineage['execution_authorized'] is False
report={'status':'Independent metadata review passed; kernel audit unlaunched','helper_sha256':sha(H),'proposal_sha256':sha(P),'candidate_sha256':sha(C),'inventory_sha256':sha(I),'prior_saved_commit':m['prior_saved_commit'],'prior_checkpoint_sha256':sha(prior_path),'exact_prior_pairs':5541,'new_imported_pairs':0,'fresh_targets':8,'total_pairs':5549,'frozen_inputs':4792,'library_count':703,'runtime_count':3705,'disjoint_stores':[{'directory':s['directory'],'pairs':len(s['pairs'])} for s in m['canonical_object_stores']],'prior_eight_stores_unchanged':True,'attempt_count':12,'ordinary_failure_count':4,'runtime_guard_stopped_attempts':0,'no_launch_stops':1,'successful_targets':success,'failures_preserved':failures,'admitted_sample_count':12,'raw_sample_count':13,'terminal_helper_receipts':6,'direct_imports':direct_imports,'generated_bindings':[],'final_source_root_review_sha256':sha(final_review_path),'firstcheck_guard_profiles':[old_limits,new_limits],'prelaunch_stop_sha256':archive['no_launch_stop']['sha256'],'audit_monitor_finally_reap_ast_exact_to5541_except_message_marker':True,'exact_command':command,'prospective_kernel_guards':p['guards'],'reference_kernel_peaks_kib':reference_peaks,'kernel_cap_scope':lineage['restoration_reason'],'failed_tighter_kernel_attempt_sha256':sha(failed_raw),'failed_tighter_kernel_log_sha256':sha(failed_log),'retry_lineage_sha256':sha(lineage_path),'all_retry_driver_function_ASTs_unchanged':True,'scope':m['scope'],'full_port_complete':False}
args.output.write_text(json.dumps(report,indent=2)+'\n')
print('5549 independent preaudit metadata passed',sha(args.output))
