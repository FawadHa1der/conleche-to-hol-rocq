"""Independent finite source/recipe consistency check. Never follow runtime input paths."""
import ast
import hashlib
import json
import pathlib

ROOT=pathlib.Path(__file__).resolve().parents[4]
CLOUD=ROOT/'verification/cloud'
AUTHOR=CLOUD/'evidence/hol-completed-audit-failure-preservation-source-v1'
OUT=pathlib.Path(__file__).resolve().parent
buffers={}
def read(p,expected=None):
    assert p.is_relative_to(CLOUD)
    raw=p.read_bytes()
    assert expected is None or hashlib.sha256(raw).hexdigest()==expected,p
    buffers[p]=raw
    return raw
def get(p,expected=None):return json.loads(read(p,expected))
manifest=get(AUTHOR/'manifest.json','aa8420cf9126c0775c6aef43137a7aeb40e2e85a3c06a4adba7ed189fb0268c8')
assert len(manifest['files'])==20
for path,entry in manifest['files'].items():
    p=ROOT/path;raw=read(p,entry['sha256']);assert len(raw)==entry['bytes']
freeze=get(AUTHOR/'freeze.json','f6cc550706041d0d28f7bf058240629e003b4f8b058874cfde63a2b52d2c8d46')
get(CLOUD/'evidence/hol-completed-audit-failure-preservation-source-freeze-collection-v1.json',
    'd37a78124bcf9cfd09c496c5354725bd02cd7c2c9ce32f3cf56a79bd4d855c75')
candidate=get(CLOUD/'hol-completed-audit-failure-preservation-source-v1.json',
 'bb8eda533c3d546b53d966314fb6e40cf18f35269706760172157b6f6ad47115')
plan=get(AUTHOR/'extra-controls.json','e08d918d0ceff984c610eb0e21092c33edc12011b33d2b9e42ee62fc29e4c850')
recipe=get(AUTHOR/'launch-recipe.json','788d47c9663fd9296daaa75315375033a2fd76e71cc3a46f41a91e3e10972281')
inv=get(CLOUD/'evidence/hol-completed-audit-failed-observation-v1/inventory.json',
 '79c63de0d86292bfcf0ac541b624179adf578ca742734ca98e23cf8fdf13760d')
expected={row['path']:row['sha256'] for row in inv.values() if row['kind']=='file'}
assert len(expected)==814 and len(plan['extra_controls'])==9
assert set(plan['extra_controls']).isdisjoint(expected)
for path,digest in plan['extra_controls'].items():
    p=pathlib.Path(path);read(p,digest);expected[path]=digest
planpath=str(AUTHOR/'extra-controls.json')
expected[planpath]=hashlib.sha256(buffers[pathlib.Path(planpath)]).hexdigest()
assert len(expected)==824 and recipe['exact_input_sha256']==expected
guard=read(AUTHOR/'exact-source-dispatch-guard.py.txt',
 '3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694').decode()
worker=str(CLOUD/'evidence/preserve-hol-completed-audit-failure-v1.py')
worker_sha='d5805c077661073e08779e726f5afc00bff6d9a0c89aecf660be81278397096f'
python='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
python_sha='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'
runner=str(CLOUD/'linux_job.py');runner_sha='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'
assert expected[runner]==runner_sha
assert recipe['python']['path']==python and recipe['python']['sha256']==python_sha
child=[python,'-I','-B','-c',guard,worker,worker_sha,expected[planpath]]
assert child==recipe['worker_command_argv']
command=[python,'-I','-B','-c',guard,runner,runner_sha,'--cwd',str(ROOT),
 '--evidence','/workspace/.proof-native/hol-completed-audit-failure-preservation-jobs-v1',
 '--timeout','180','--rss-gib','2','--reserve-gib','7','--lock','/workspace/.proof-linux/proof.lock']
for p in sorted(expected):command.extend(['--input',p])
destination=str(CLOUD/'evidence/hol-completed-audit-failure-preserved-v1')
outputs=[destination+'/'+n for n in ['inventory-before.json','inventory-after.json','whole-failed-audit-generation.tar.gz','archive-manifest.json']]
assert outputs==recipe['expected_output_paths']
for p in outputs:command.extend(['--output',p])
command.extend(['--',*child]);assert command==recipe['runner_command_argv']
policy={'rss_cap_bytes':2*2**30,'timeout_seconds':180,'reserve_bytes':7*2**30,
        'sampling_seconds':0.1,'lock':'/workspace/.proof-linux/proof.lock'}
assert recipe['policy']==plan['policy']==policy
assert recipe['minimum_headroom_bytes']==9*2**30 and recipe['minimum_free_disk_bytes']==2*2**30
assert recipe['destination']==destination and recipe['ready'] is False
for obj in [recipe,plan,candidate,manifest,freeze]:
    assert obj['execution_authorization'] is False and obj['proof_acceptance'] is False and obj['full_port_complete'] is False
for key in ['actual_fresh_absence','actual_resources','actual_root_activation']:assert recipe[key] is None
for key in ['actual_activation','actual_archive','actual_fresh_absence','actual_resources','actual_runner_terminal']:assert candidate[key] is None
assert candidate['historical_absence_is_current_admission'] is False and candidate['usable_as_origin'] is False
assert candidate['finite_archive_plan']['planned_archive_members']==829

def functions(raw):return {n.name:ast.dump(n,include_attributes=False) for n in ast.parse(raw).body if isinstance(n,ast.FunctionDef)}
old=CLOUD/'evidence/preserve-persistent-string-promotion-generation3-failure-v1.py'
new=pathlib.Path(worker);a=functions(buffers[old]);b=functions(buffers[new])
unchanged=sorted(k for k in a.keys()&b.keys() if a[k]==b[k])
assert unchanged==['complete_gzip','need','save']
assert len(b)==19
guard_ast=ast.parse(guard)
assert not any(isinstance(n,(ast.Import,ast.ImportFrom)) and
 any(a.name.split('.')[0] in {'subprocess','socket','runpy'} for a in n.names) for n in ast.walk(guard_ast))
assert 'exec(compile(source,p,"exec",dont_inherit=True,optimize=0)' in guard
for required in ['sys.flags.isolated','sys.flags.ignore_environment','sys.flags.no_user_site',
                 'sys.flags.optimize==0','sys.dont_write_bytecode','os.fstat(stream.fileno())',
                 'before.st_nlink==1','PYTHONPATH','GLIBC_TUNABLES','LD_','DYLD_']:
    assert required in guard
pure=json.loads((OUT/'pure-worker-test-results.json').read_bytes())
assert pure['worker_sha256']==worker_sha and pure['positives']==7 and pure['negatives']==62
for p,raw in buffers.items():assert p.read_bytes()==raw
report={'schema':'failed_audit_preserver_independent_recipe_check_v1','status':'source_recipe_consistent',
 'checked_repository_sources':{str(p):hashlib.sha256(raw).hexdigest() for p,raw in sorted(buffers.items())},
 'all_inputs_reread_unchanged':True,'author_manifest_members':20,'exact_runner_input_files':824,
 'original_members':819,'new_explicit_controls':9,'plan_included':True,'planned_archive_members':829,
 'exact_reconstructed_runner_argv_tokens':len(command),'exact_guarded_worker_argv':True,
 'interpreter_is_separately_guarded_executable_not_a_declared_archive_input':python not in expected,
 'unchanged_prior_helper_AST':unchanged,'changed_shared_functions':sorted(k for k in a.keys()&b.keys() if a[k]!=b[k]),
 'policy':policy,'minimum_headroom_bytes':9*2**30,'minimum_disk_bytes':2*2**30,
 'historical_absence_is_not_fresh_admission':True,'actual_root_anchors_null':True,
 'actual_binary_or_original_inventory_paths_read':False,'actual_dispatch_guard_or_runner_executed':False,
 'actual_preservation_executed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with (OUT/'recipe-check-results.json').open('x') as f:json.dump(report,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({k:report[k] for k in ['status','exact_runner_input_files','planned_archive_members',
 'exact_reconstructed_runner_argv_tokens','unchanged_prior_helper_AST','actual_preservation_executed']}))
