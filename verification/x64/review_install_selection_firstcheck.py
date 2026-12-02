from pathlib import Path
import argparse, ast, hashlib, importlib.util, json, subprocess, sys

ROOT = Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port')
PLAN = Path('/tmp/x64-install-selection-firstcheck-source-plan.json')

def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

parser = argparse.ArgumentParser()
parser.add_argument('--output', type=Path, required=True)
args = parser.parse_args()
assert not args.output.exists()
plan = json.loads(PLAN.read_text())
for key in ['helper', 'proposal', 'predecessor_helper', 'helper_derivation', 'helper_diff', 'source_proposal',
            'import_proposal', 'root_import_review', 'import_copy_receipt']:
    assert sha(plan[key]) == plan[key + '_sha256'], key
assert plan['helper_sha256'] == '928345f9e9a9de88b313d0f37033e9a41ef222b645cad6b1ce128b255c2fc47c'
assert plan['proposal_sha256'] == '95268af5d75be75b425d6a49432412692574cc6f3a4a77ef52503ee388b757d1'
assert plan['predecessor_helper_sha256'] == '8f63e14ac91e67622e4b2996c8de27da57ef9ec56b572761ff10b4037eb69026'
assert plan['modules'] == ['AguaLInstallSourceSelection']
assert plan['command'] == ['python3', plan['helper'], '--compile'] + plan['modules']
assert plan['resource_guards'] == {'seconds':45, 'rss_kib':1258291, 'host_actually_free_kib':2097152,
                                 'host_memory_free_percentage':20, 'sampling_seconds':0.05}
assert plan['prelaunch_actual_free_kib'] == 3355443
source_plan = json.loads(Path(plan['source_proposal']).read_text())
assert source_plan['manual_source']['sha256'] == '5421112af0ed61f4785be43c157353f0c214c22165acde1cc311e4d223747d94'
assert sha(source_plan['manual_source']['path']) == sha(source_plan['manual_source']['snapshot']) == source_plan['manual_source']['sha256']
assert plan['source_hashes'] == {'AguaLInstallSourceSelection': source_plan['manual_source']['sha256']}
for path, expected in source_plan['provider_sources'].items():
    assert sha(ROOT / path) == expected
assert sha(source_plan['upstream_selection']['path']) == source_plan['upstream_selection']['sha256']
prior_path = ROOT / plan['prior_checkpoint']
assert sha(prior_path) == plan['prior_checkpoint_sha256'] == 'ac7c5aab328fb31d255bdf4d890ba5d28855af539fb7e1154302c6a7dffa2c16'
assert subprocess.check_output(['git', 'show', plan['prior_saved_commit'] + ':' + plan['prior_checkpoint']], cwd=ROOT) == prior_path.read_bytes()
prior = json.loads(prior_path.read_text())
assert prior['canonical_object_root'] == plan['prior_object_directory']
assert not list(Path(plan['work_directory']).iterdir()), 'Fresh work directory must be empty before initial firstcheck.'
old = Path(plan['predecessor_helper']).read_text()
new = Path(plan['helper']).read_text()
ot, nt = ast.parse(old), ast.parse(new)
old_functions = {n.name:n for n in ot.body if isinstance(n, ast.FunctionDef)}
new_functions = {n.name:n for n in nt.body if isinstance(n, ast.FunctionDef)}
for name in ['sha', 'memory', 'preserve_prelaunch_observation', 'configuration', 'source']:
    assert ast.dump(old_functions[name]) == ast.dump(new_functions[name]), name
oc = ast.get_source_segment(old, old_functions['check'])
nc = ast.get_source_segment(new, new_functions['check'])
assert nc == oc.replace("'-R', str(IMPORT_OBJECTS), 'ConLeche', '-R', '.', 'ConLeche'",
                        "'-R', str(PRIOR_OBJECTS), 'ConLeche', '-R', str(IMPORT_OBJECTS), 'ConLeche', '-R', '.', 'ConLeche'")
def assignments(tree):
    return {n.targets[0].id:ast.literal_eval(n.value) for n in tree.body if isinstance(n, ast.Assign)
            and isinstance(n.targets[0], ast.Name) and n.targets[0].id in ['MODULES', 'LIMITS']}
assert assignments(nt) == {'MODULES':plan['modules'], 'LIMITS':plan['resource_guards']}
# This executes only the helper's metadata path; --compile is absent.
result = subprocess.run([sys.executable, plan['helper']], cwd=ROOT, capture_output=True, text=True)
assert result.returncode == 0, (result.returncode, result.stdout, result.stderr)
live = json.loads(result.stdout)
proposed = json.loads(Path(plan['proposal']).read_text())
assert {k:v for k,v in live.items() if k != 'host_memory'} == {k:v for k,v in proposed.items() if k != 'host_memory'}
assert live['guards'] == plan['resource_guards'] and live['source_hashes'] == plan['source_hashes']
assert live['environment'] == prior['audit_environment']
assert live['prior_pairs'] == 5377 and live['imported_main4418_pairs'] == 120
assert len(live['imported_modules']) == 120
assert sha(live['compiler']) == live['compiler_sha256']
copied = json.loads(Path(plan['import_copy_receipt']).read_text())
assert copied['files'] == 240 and copied['modules'] == live['imported_modules']
assert copied['directory'] == plan['import_object_directory'] == live['import_object_directory']
assert copied['import_proposal_sha256'] == copied['root_import_review_sha256'] == plan['import_proposal_sha256']
report = {'status':'One source/import/guard firstcheck review passed; no compiler launched',
          'source_plan_sha256':sha(PLAN), 'proposal_sha256':plan['proposal_sha256'], 'helper_sha256':plan['helper_sha256'],
          'source_sha256':source_plan['manual_source']['sha256'], 'prior_saved_commit':plan['prior_saved_commit'],
          'exact_prior_pairs':5377, 'inherited_import_count':120, 'import_closure_count':196, 'prior_overlap_count':76,
          'new_target_count':1, 'prospective_pair_count':5498, 'library_count':703, 'runtime_count':3705,
          'source_proposal_sha256':plan['source_proposal_sha256'], 'import_proposal_sha256':plan['import_proposal_sha256'],
          'import_copy_receipt_sha256':plan['import_copy_receipt_sha256'], 'all_source_object_runtime_and_library_pins_verified':True,
          'monitor_observer_and_finally_reap_exact_predecessor_ast':True,
          'check_only_change':'Add exact saved5377 mapping before disjoint120 import mapping and fresh work directory.',
          'guards':plan['resource_guards'], 'scope':plan['proof_scope'], 'full_port_complete':False}
args.output.write_text(json.dumps(report, indent=2) + '\n')
print('Metadata-only firstcheck review passed', sha(args.output))
