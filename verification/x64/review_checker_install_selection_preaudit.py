"""Independent metadata review for the one-source5498 target audit.
No proof process, object copy, Docker command or shared status mutation.
"""
from pathlib import Path
import argparse, ast, hashlib, importlib.util, json, re, subprocess

R = Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port')
N = R.parent / '.proof-native'
H = R / 'verification/x64/verify_checker_install_selection_native.py'
P = R / 'verification/logs/x64-install-selection-native-audit-proposal.json'
C = N / 'x64-install-selection5498/checkpoint.json'
I = N / 'x64-install-selection5498/modules.json'

def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

parser = argparse.ArgumentParser()
parser.add_argument('--output', type=Path, required=True)
args = parser.parse_args()
assert not args.output.exists()
assert sha(H) == '1c81e5d157a663cf8ed55a9bb7cfc433a0b0fd1ab8e018611593aceb8cf1bf24'
old_path = R / 'verification/x64/verify_checker_install_pins_native.py'
assert sha(old_path) == '3b29a905bee45afbd9ea3e9847fedc388f775bfcff677aec05fe2aac2e8b59cb'
old = old_path.read_text()
new = H.read_text()
old_tree, new_tree = ast.parse(old), ast.parse(new)
of = {n.name:n for n in old_tree.body if isinstance(n, ast.FunctionDef)}
nf = {n.name:n for n in new_tree.body if isinstance(n, ast.FunctionDef)}
for name in ['digest', 'write', 'memory', 'runtime', 'check_pairs', 'check_files', 'review']:
    assert ast.dump(of[name]) == ast.dump(nf[name]), name
assert ast.dump(nf['audit']) == ast.dump(ast.parse(ast.get_source_segment(old, of['audit']).replace('5377', '5498')).body[0])
spec = importlib.util.spec_from_file_location('selection_audit_review_only', H)
helper = importlib.util.module_from_spec(spec)
spec.loader.exec_module(helper)
m, p = helper.review()
assert sha(C) == p['candidate_manifest_sha256'] and sha(I) == p['module_inventory_sha256']
assert p['guards'] == {'rss_limit_kib':1258291, 'host_actually_free_kib_floor':2097152,
                       'host_memory_free_percentage_floor':20, 'sampling_seconds':0.2, 'additional_time_limit_seconds':600}
assert p['native_environment']['OCAMLRUNPARAM'] == 'o=20'
assert m['full_port_complete'] is False and m['final_recursive_audit_required'] is True
prior_path = R / m['prior_checkpoint']
assert subprocess.check_output(['git', 'show', m['prior_saved_commit'] + ':' + m['prior_checkpoint']], cwd=R) == prior_path.read_bytes()
prior = json.loads(prior_path.read_text())
assert p['native_environment'] == prior['audit_environment']
assert p['prior_pairs'] == 5377 and p['audited_imported_pairs'] == 120
assert p['source_object_pairs'] == 5498 and p['dependency_pairs'] == 5497
assert p['new_targets'] == list(m['targets']) == ['AguaLInstallSourceSelection']
source = R / 'rocq/AguaLInstallSourceSelection.v'
assert sha(source) == '5421112af0ed61f4785be43c157353f0c214c22165acde1cc311e4d223747d94'
assert m['targets']['AguaLInstallSourceSelection']['object_sha256'] == '9a53de31bf1734d35a8ef7b7c6d161d2736d94a917391ec5d77a83dd0c4406c7'
all_names = set()
for store, count in zip(m['canonical_object_stores'], [5377, 120, 1]):
    directory = Path(store['directory'])
    names = set(store['pairs'])
    assert len(names) == count and not all_names.intersection(names)
    all_names |= names
    assert {f.stem for f in directory.glob('*.vo')} == names, directory
    for name, pair in store['pairs'].items():
        for ext, key in [('.v', 'source_sha256'), ('.vo', 'object_sha256')]:
            assert sha(directory / (name + ext)) == pair[key], (name, ext)
assert len(all_names) == 5498
assert [s['directory'] for s in m['canonical_object_stores']] == p['native_object_directories']
expected_command = [p['native_checker']['path'], '-silent', '-o', '-coqlib', str(N / 'linux-coqlib')]
for directory in p['native_object_directories']:
    expected_command += ['-R', directory, 'ConLeche']
expected_command += m['recursively_rechecked_standard_roots'] + ['-norec', 'ConLeche.AguaLInstallSourceSelection']
assert p['command'] == expected_command
assert p['command'].count('ConLeche.AguaLInstallSourceSelection') == 1
assert '-admit' not in p['command'] and '-norec' in p['command']
assert p['native_runtime_artifacts_verified'] == 3705 and p['byte_identical_linux_libraries'] == 703
assert len(m['files']) == p['frozen_input_count'] == 4504
archive = json.loads((R / m['compilation']['attempt_archive']).read_text())
assert len(archive['attempts']) == 1
a = archive['attempts'][0]
sample = json.loads(a['prelaunch_sample_raw_text'])
assert sample['required_prelaunch_actually_free_kib'] == 3355443
assert sample['captured_free_meets_floor'] and sample['captured_percentage_meets_floor']
assert sample['memory_sample']['host_actually_free_kib'] == 8639344
assert a['receipt']['exit_code'] == 0 and a['receipt']['resource_stop'] is None and a['receipt']['monitor_error'] is None
assert archive['helper_log']['helper_exit_code'] == 0 and archive['helper_log']['helper_wait_returned']
assert hashlib.sha256(archive['helper_log']['raw_text'].encode()).hexdigest() == archive['helper_log']['sha256']
imported = m['import_provenance']
assert imported['dependency_closure_count'] == 196 and imported['imported_module_count'] == 120 and imported['overlap_count'] == 76
assert imported['fully_recursive_provenance']['module_count'] == 3070
assert imported['fully_recursive_provenance']['all_196_source_object_pairs_exactly_equal']
report = {'status':'Independent metadata review passed; one kernel audit remains unlaunched',
          'helper_sha256':sha(H), 'proposal_sha256':sha(P), 'candidate_sha256':sha(C), 'inventory_sha256':sha(I),
          'prior_saved_commit':m['prior_saved_commit'], 'prior_checkpoint_sha256':sha(prior_path),
          'exact_prior_pairs':5377, 'explicit_audited_imports':120, 'fresh_targets':1, 'total_pairs':5498,
          'frozen_inputs':4504, 'library_count':703, 'runtime_count':3705,
          'disjoint_object_stores':[{'directory':s['directory'],'pairs':len(s['pairs'])} for s in m['canonical_object_stores']],
          'inherited_sources_objects_not_recompiled_or_recopied':True,
          'single_firstcheck_attempt':a['receipt'], 'raw_sample_sha256':a['prelaunch_sample_sha256'],
          'no_ordinary_failures_or_prelaunch_stops':True,
          'source_and_statement_scope_read_by_root_before_firstcheck':True,
          'audit_monitor_observer_finally_reap_ast_equal_to5377_except_message_marker':True,
          'exact_command':p['command'], 'unchanged_guards':p['guards'], 'scope':m['scope'], 'full_port_complete':False}
args.output.write_text(json.dumps(report,indent=2) + '\n')
print('5498 independent preaudit metadata passed', sha(args.output))
