from pathlib import Path
import ast, hashlib, json
w = Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight')
n = w / '.proof-native'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
helper = Path('/tmp/conleche-main4418-native-kernel.py')
assert not helper.exists()
header = '''from pathlib import Path
import argparse,json,hashlib,subprocess,time,re,os,sys
w=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight')
r=w/'port';n=w/'.proof-native';b=n/'build';prefix=n/'opam/conleche-native'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
parser=argparse.ArgumentParser();mode=parser.add_mutually_exclusive_group(required=True)
mode.add_argument('--review-only',action='store_true');mode.add_argument('--audit',action='store_true')
args=parser.parse_args()
proposal_path=n/'main4418-native-audit-proposal.json'
proposal=json.loads(proposal_path.read_text())
assert proposal['helper_sha256']==sha(Path(__file__))
for path,h in proposal['setup_metadata'].items():assert sha(path)==h,path
for path,h in proposal['predecessor_helpers'].items():assert sha(path)==h,path
assert sha(proposal['metadata_setup_helper'])==proposal['metadata_setup_helper_sha256']
load=lambda k:json.loads((n/('main4418-'+k+'.json')).read_text())
mods=load('new');order=load('order');frozen=load('frozen');extra=load('extra');prior=load('prior-verified')
assert len(mods)==8 and len(order)==4418 and len(frozen)==4420
previous=json.loads((r/prior['checkpoint']).read_text());assert sha(r/prior['checkpoint'])==prior['checkpoint_sha256']
assert previous['module_count']==len(previous['objects'])==4410
assert previous['assumption_categories']=='all four empty' and previous['final_recursive_audit_required']
assert subprocess.check_output(['git','show',prior['saved_commit']+':'+prior['checkpoint']],cwd=r)==(r/prior['checkpoint']).read_bytes()
objects=load('native-new-objects');assert set(objects)==set(mods)==set(proposal['new_objects']) and objects==proposal['new_objects']
all_objects={**previous['objects'],**objects};assert len(all_objects)==4418 and list(all_objects)==order
assert proposal['guards']=={'seconds':600,'rss_kib':12582912,'host_memory_free_percentage_floor':20,'sampling_seconds':0.5}
assert proposal['final_recursive_audit_required'] and not proposal['full_port_complete']
def check():
 for p,h in {**previous.get('transcription_files',{}),**proposal['source_files'],**extra}.items():assert sha(r/p)==h,p
 for p,h in proposal['original_registration_files'].items():assert sha(r/p)==h,p
 for p,h in proposal['proposed_registration_files'].items():assert sha(Path(proposal['proposed_registration_directory'])/Path(p).name)==h,p
 for name,pair in all_objects.items():
  assert sha(r/'rocq'/(name+'.v'))==pair['source_sha256'],name
  for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(b/(name+ext))==pair[key],(name,ext)
 for name,pair in objects.items():
  for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(Path(proposal['successful_source_object_snapshot'])/(name+ext))==pair[key],(name,ext,'preserved')
 old='/usr/lib/aarch64-linux-gnu/ocaml/5.4.1/coq/'
 assert len(previous['installed_library_inventory'])==703
 for path,h in previous['installed_library_inventory'].items():
  assert path.startswith(old),path
  assert sha(n/'linux-coqlib'/path[len(old):])==h,path
 provenance_path=r/proposal['native_provenance'];assert sha(provenance_path)==proposal['native_provenance_sha256']
 provenance=json.loads(provenance_path.read_text());assert len(provenance['native_artifact_sha256'])==3705
 for p,h in provenance['native_artifact_sha256'].items():assert sha(Path(p))==h,p
 assert sha(proposal['native_checker']['path'])==proposal['native_checker']['sha256']
check()
env=dict(os.environ,**proposal['native_environment'])
assert env['OCAMLRUNPARAM']=='o=20'
cmd=[str(prefix/'bin/coqchk'),'-silent','-o','-coqlib',str(n/'linux-coqlib'),'-R',str(b),'ConLeche',
     'Stdlib.Arith.PeanoNat','Corelib.ssr.ssrunder']+[x for m in mods for x in ['-norec','ConLeche.'+m]]
assert cmd==proposal['command']
if args.review_only:
 print('MAIN4418_METADATA_ONLY_PASS:4410 exact prior pairs+8 preserved new pairs;4420 proposed inputs;703 libraries;3705 runtime; no compiler or checker launched',flush=True)
 raise SystemExit(0)
for name in ['emit_rocq_usage.py','emit_rocq_nat_pins.py']:
 subprocess.run(['python3',str(r/'verification'/name),'--check'],check=True)
log=r/proposal['kernel_log']
assert not log.exists() and not Path(proposal['audit_receipt']).exists()
'''
old = Path('/tmp/conleche-main4410-native-kernel.py').read_text()
block = old[old.index('peak=0;min_free=100;start=time.monotonic()'):old.index("(n/'main4410-audited-new-objects.json').write_text")]
block = block.replace('MAIN4410', 'MAIN4418')
block = block.replace("with log.open('w')as out:", "with log.open('x')as out:")
block = block.replace(" out.write('All4412 frozen inputs,1 new provenance input,4410 source/object pairs and703 exact Linux libraries verified.\\n')", " out.write('All4420 proposed source/registration inputs, preserved firstcheck evidence,4418 source/object pairs and703 exact Linux libraries verified.\\n')")
block = block.replace(" out.write('Independent native kernel; exact4409 previously audited dependencies reused; all1 new targets checked.\\n')", " out.write('Independent native kernel; exact4410 previously audited dependencies reused; all8 new targets checked. Objects are successful firstchecks, not a new controlled rebuild.\\n')")
footer = '''receipt={'status':'all8_new_targets_independently_kernel_checked_exact4410_audited_dependencies',
 'exit_code':0,'checker_exited_and_reaped':True,'all_four_assumption_categories_empty':True,
 'resource_stop':False,'monitor_error':None,'seconds':elapsed,'peak_rss_kib':peak,
 'minimum_host_memory_free_percentage':min_free,'guards':proposal['guards'],
 'command':cmd,'environment':proposal['native_environment'],
 'proposal_sha256':sha(proposal_path),'helper_sha256':sha(Path(__file__)),
 'kernel_log':proposal['kernel_log'],'kernel_log_sha256':sha(log),'new_objects':objects,
 'full_port_complete':False,'final_recursive_audit_required':True}
Path(proposal['audit_receipt']).write_text(json.dumps(receipt,indent=2)+'\\n')
(n/'main4418-audited-new-objects.json').write_text(json.dumps(objects,indent=2)+'\\n')
print('MAIN4418 native kernel audit and all identity rechecks passed; no Docker export or registration mutation',elapsed,peak,min_free,flush=True)
'''
helper.write_text(header + block + footer)
compile(helper.read_text(), str(helper), 'exec')
# The entire existing monitoring/termination/reaping try statement stays exact.
oldtree, newtree = ast.parse(old), ast.parse(helper.read_text())
oldtries = [node for node in ast.walk(oldtree) if isinstance(node, ast.Try)]
newtries = [node for node in ast.walk(newtree) if isinstance(node, ast.Try)]
assert len(oldtries) == len(newtries) and [ast.dump(t) for t in oldtries] == [ast.dump(t) for t in newtries]
p = json.loads((n / 'main4418-native-audit-proposal-base.json').read_text())
p.update({'helper':str(helper), 'helper_sha256':sha(helper),
          'metadata_setup_helper':'/tmp/conleche-main4418-prepare.py', 'metadata_setup_helper_sha256':sha('/tmp/conleche-main4418-prepare.py'),
          'kernel_derivation_helper':str(Path(__file__)), 'kernel_derivation_helper_sha256':sha(Path(__file__)),
          'predecessor_monitor_try_finally_ast_exact':True,
          'kernel_invocation':['python3',str(helper),'--audit'],
          'review_invocation':['python3',str(helper),'--review-only'],
          'automatic_docker_export_removed':True, 'accepted_registration_mutation_before_audit':False})
out = n / 'main4418-native-audit-proposal.json';assert not out.exists()
out.write_text(json.dumps(p,indent=2)+'\n')
receipt = {'status':'kernel_package_frozen_metadata_only_no_checker_launch', 'helper':str(helper), 'helper_sha256':sha(helper),
           'proposal':str(out), 'proposal_sha256':sha(out), 'successful_new_pairs':p['new_objects'],
           'prior_checkpoint_sha256':p['prior_checkpoint_sha256'], 'prior_saved_commit':p['prior_saved_commit'],
           'source_plan_sha256':p['source_plan_sha256'], 'import_experiment_sha256':p['source_import_experiment_sha256'],
           'original_monitor_try_finally_ast_exact':True, 'guards':p['guards'],
           'independent_kernel_audit_pending':True, 'full_port_complete':False, 'final_recursive_audit_required':True}
receiptpath = n / 'main4418-kernel-package-receipt.json';assert not receiptpath.exists()
receiptpath.write_text(json.dumps(receipt,indent=2)+'\n')
for path in [helper,out,receiptpath]:print(path,sha(path))
