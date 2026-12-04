#!/usr/bin/env python3
"""Independent finite source/request review. No runtime, process or preserver execution."""
import argparse
import ast
import copy
import hashlib
import json
from pathlib import Path
import re

ROOT=Path('/workspace/conleche-to-hol-rocq')
CLOUD=ROOT/'verification/cloud'
HERE=Path(__file__).parent
REQUEST=CLOUD/'native-conagua-failure-preservation-request-v4.json'
CANDIDATE=CLOUD/'native-conagua-failure-preservation-launch-candidate-v4.json'
SOURCE=CLOUD/'preserve_native_conagua_failure_v4.py'
RUNNER=CLOUD/'linux_job.py'
GUARD=CLOUD/'evidence/native-conagua-failure-preservation-request-v4/guard-program-v4.py'
PYTHON='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
PYTHON_SHA='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'
SOURCE_SHA='1df64db44e02dbdcc1623926e10e109823126c3371ceaf89cd0c08d75639dc5b'
RUNNER_SHA='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'
DEST=str(CLOUD/'evidence/native-conagua-default-failure-preservation-v4')
EXTRAS={str(CLOUD/p) for p in ['NATIVE_CONAGUA_FAILURE_PRESERVATION_V4.md',
 'evidence/native-conagua-failure-preserver-source-v4/source-freeze.json',
 'native-conagua-failure-preserver-independent-source-review-v4.json',
 'native-conagua-failure-preserver-root-source-review-v4.json']}
FLAGS=('build_integrity_accepted','successful_native_audit_run','proof_acceptance','full_port_complete')
checked={}


def h(raw):return hashlib.sha256(raw).hexdigest()
def load(path,expected=None):
 path=Path(path)
 assert path.is_relative_to(CLOUD)and path.suffix in('.py','.md','.json','.log'),path
 raw=path.read_bytes();digest=h(raw)
 if expected is not None:assert digest==expected,(path,digest)
 checked[str(path)]=digest
 return raw

def jload(path,expected=None):return json.loads(load(path,expected))
def require(ok,message):
 if not ok:raise ValueError(message)


request=jload(REQUEST,'3d302442e126a3d9783235eeb08ca0fec17d2843439f3b62fbe82f4d24f54986')
candidate=jload(CANDIDATE,'231b9bab430dfca476dba6cd09b586c0928afbb821e56b2c85ba35e2e1672bb4')
source_raw=load(SOURCE,SOURCE_SHA);source_ast=ast.parse(source_raw)
runner_raw=load(RUNNER,RUNNER_SHA);runner_ast=ast.parse(runner_raw)
guard=load(GUARD,'e46835eb0f83aa677a6127ca2072d4153399af081e10cd02db5bac120a3d7984').decode()
manifest=jload(CLOUD/'evidence/native-conagua-failure-preservation-request-v4/manifest.json',
 'f0ae6e0834695c9e62700d8f6d0a0ace4293046638f4523498aa838834aadcd6')
for rel,row in manifest['files'].items():assert len(load(ROOT/rel,row['sha256']))==row['bytes']
for p,digest in manifest['source_and_small_metadata_inputs_rechecked'].items():load(p,digest)
root=jload(CLOUD/'native-conagua-failure-preserver-root-source-review-v4.json',
 'b44e85818fb252636054c6a11c698d6551aa0398e94ed46952df29bdf40eef81')
for p,digest in root['checked_files'].items():load(p,digest)

# Only these lexical declarations are evaluated. No module import, observer,
# terminal gate, archive function, runtime lookup, stat/resolve/open or process API.
constants={'ROOT','CLOUD','SELF_SOURCE','PROOF','PROJECT','OUTPUT','ATTEMPT','PYTHON_ALIAS','PYTHON_TARGET',
 'CONTROL_SUFFIXES','EVIDENCE_CONTROL_DIRECTORIES','FAILURE_ANCHORS','REF_KEYS'}
functions={'require','absolute','source_scope'}
selected=[]
for node in source_ast.body:
 if isinstance(node,ast.Assign)and len(node.targets)==1 and isinstance(node.targets[0],ast.Name)and node.targets[0].id in constants:
  selected.append(node)
 elif isinstance(node,ast.FunctionDef)and node.name in functions:
  assert not any(isinstance(x,ast.Attribute)and x.attr in('stat','lstat','resolve','open','read_bytes','read_text','iterdir','rglob')for x in ast.walk(node))
  selected.append(node)
scope={'Path':Path}
exec(compile(ast.Module(body=selected,type_ignores=[]),'<pure-scope-subset>','exec'),scope)
assert set(scope)-{'__builtins__','Path'}==constants|functions
anchors=scope['FAILURE_ANCHORS']
old_launch=CLOUD/'evidence/native-conagua-default-actual-launch-v1'
paths={
 'receipt':str(scope['ATTEMPT']/'receipt.json'),'phase':str(scope['OUTPUT']/'phase.json'),
 'artifacts':str(scope['OUTPUT']/'artifacts.json'),'build_log':str(scope['OUTPUT']/'build.log'),
 'freshness_log':str(scope['OUTPUT']/'freshness.log'),'worker_command_log':str(scope['ATTEMPT']/'command.log'),
 'outer_log':str(scope['PROOF']/'cloud-bootstrap/native-conagua-default-v1.log'),
 'outer_collection':str(old_launch/'outer-session-collection.json'),'outer_outcome':str(old_launch/'outer-outcome.json'),
 'preflight':str(old_launch/'preflight.json'),'group_absence':str(old_launch/'post-terminal-group-absence.json'),
 'root_failure_observation':str(CLOUD/'evidence/native-conagua-default-failure-v1/root-failure-observation.json')}
# Extract actual unchanged runner argparse construction, never runner main/run.
main=next(n for n in runner_ast.body if isinstance(n,ast.FunctionDef)and n.name=='main')
parser_nodes=[]
for node in main.body:
 if isinstance(node,ast.Assign)and any(isinstance(x,ast.Name)and x.id=='args'for x in node.targets):break
 parser_nodes.append(node)
parserns={'argparse':argparse,'Path':Path,'DEFAULT_LOCK':Path('/workspace/.proof-linux/proof.lock'),'__doc__':'source-only parser'}
exec(compile(ast.Module(body=parser_nodes,type_ignores=[]),'<runner-argparse-only>','exec'),parserns)


def validate(req,can,guard_text):
 require(set(req)=={'schema','authorization','preserver_sha256','references','extra_controls','output_directory',*FLAGS},'request schema keys')
 require(req['schema']=='native_conagua_failed_attempt_preservation_request_v4','request schema')
 require(req['authorization']=='root_authorized_readonly_failed_attempt_after_collected_exit1_and_group_absence','inert authorization literal')
 require(all(req[f]is False and can[f]is False for f in FLAGS),'false acceptance flags')
 require(req['preserver_sha256']==SOURCE_SHA,'preserver pin')
 require(set(req['references'])==set(anchors)==scope['REF_KEYS']and len(anchors)==12,'twelve reference keys')
 require(all(req['references'][k]=={'path':paths[k],'sha256':anchors[k]}for k in anchors),'exact twelve paths and digests')
 require(set(req['extra_controls'])==EXTRAS and all(req['extra_controls'][p]==checked[p]for p in EXTRAS),'four exact extras')
 require(req['output_directory']==can['output_directory']==DEST,'fixed output path')
 for p in [REQUEST,CANDIDATE,GUARD,SOURCE,RUNNER,*map(Path,EXTRAS),*map(Path,paths.values())]:
  require(scope['source_scope'](p)==p,'pure source scope')
 require(can['request']=={'path':str(REQUEST),'sha256':h((json.dumps(req,indent=2,sort_keys=True)+'\n').encode())},'request serialization pin')
 require(can['guard']=={'path':str(GUARD),'sha256':h(guard_text.encode())},'guard serialization pin')
 tree=ast.parse(guard_text)
 values={n.targets[0].id:ast.literal_eval(n.value)for n in tree.body if isinstance(n,ast.Assign)and isinstance(n.targets[0],ast.Name)and n.targets[0].id in('expected_python','expected_python_sha','allowed')}
 require(values=={'expected_python':PYTHON,'expected_python_sha':PYTHON_SHA,'allowed':{str(SOURCE):SOURCE_SHA,str(RUNNER):RUNNER_SHA}},'guard exact allowlist')
 raw_assignments=[n for n in ast.walk(tree)if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='raw'for t in n.targets)]
 require(len(raw_assignments)==1 and ast.unparse(raw_assignments[0].value)=='script.read_bytes()','one script buffer read')
 hashes=[n for n in ast.walk(tree)if isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute)and n.func.attr=='sha256']
 require(any(ast.unparse(n)=='hashlib.sha256(raw)'for n in hashes),'raw buffer hashed')
 compilations=[n for n in ast.walk(tree)if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='compile']
 require(len(compilations)==1 and isinstance(compilations[0].args[0],ast.Name)and compilations[0].args[0].id=='raw','same raw buffer compiled')
 require({k.arg:ast.literal_eval(k.value)for k in compilations[0].keywords}=={'dont_inherit':True,'optimize':0},'unoptimized noninherited compilation')
 require(all(s in guard_text for s in ['sys.flags.isolated','sys.flags.ignore_environment','sys.flags.no_user_site','sys.flags.optimize != 0','sys.dont_write_bytecode',
  '"COQPATH"','"ROCQPATH"','"OCAMLPARAM"','"OCAMLRUNPARAM"','"GLIBC_TUNABLES"','"PYTHONOPTIMIZE"','"LD_"','"DYLD_"']),'isolation and active override checks')
 require('runpy'not in guard_text and 'sys.path'not in guard_text,'no path insertion or script reopen')
 inputs={str(RUNNER):RUNNER_SHA,str(SOURCE):SOURCE_SHA,str(REQUEST):can['request']['sha256'],str(GUARD):can['guard']['sha256'],PYTHON:PYTHON_SHA,**req['extra_controls']}
 require(can['command_inputs_sha256']==inputs,'exact nine explicit input pins')
 child=[PYTHON,'-I','-B','-c',guard_text,str(SOURCE),SOURCE_SHA,'--specification',str(REQUEST),'--specification-sha256',can['request']['sha256']]
 require(can['child_command_argv']==child,'guarded child argv')
 outputs=[DEST+'/'+n for n in ('inventory-before.json','preservation-scope.json','inventory-after.json','archive-manifest.json')]
 argv=[PYTHON,'-I','-B','-c',guard_text,str(RUNNER),RUNNER_SHA,'--cwd',str(ROOT),'--evidence','/workspace/.proof-native/native-conagua-failure-preservation-jobs-v4',
  '--timeout','3600','--rss-gib','2','--reserve-gib','7','--lock','/workspace/.proof-linux/proof.lock']
 for p in sorted([*inputs,str(CANDIDATE)]):argv.extend(['--input',p])
 for p in outputs:argv.extend(['--output',p])
 argv.extend(['--',*child])
 require(can['command_argv']==argv and can['expected_outputs']==outputs,'complete runner argument reconstruction')
 args=parserns['parser'].parse_args(argv[7:])
 require(args.timeout==3600.0 and args.rss_gib==2.0 and args.reserve_gib==7.0 and args.command==['--',*child],'real frozen argparse interpretation')
 require(can['resource_policy']=={'rss_cap_bytes':2*1024**3,'timeout_seconds':3600,'reserve_bytes':7*1024**3,
  'minimum_headroom_bytes':9*1024**3,'minimum_disk_free_bytes':16*1024**3,'sampling_seconds':0.1,'sampling_is_not_a_hard_allocation_reservation':True},'resource policy')
 require(can['failed_native_contract']=={'original_outer_exit_code':1,'original_runner_status':'command_failed',
  'original_receipt_has_outputs':False,'original_receipt_has_final_memory':False,'original_phase_error':'RuntimeError: Compiler reported an admitted declaration',
  'original_child_build_freshness_exit_codes':[0,0],'original_runner_receipt_rewritten':False,'successful_native_audit_requested':False,
  'new_archival_runner_success_does_not_change_original_failure':True},'failure-only contract')
 require(can['actual_execution_authorized']is False and can['actual_preservation_invoked']is False,'not activated')
 require(can['lock_scope']['outer_linux_job_acquires_shared_lock']is True and can['lock_scope']['preserver_acquires_lock']is False and can['lock_scope']['preserver_starts_inner_jobs']is False,'outer versus preserver lock scope')
 require(can['scheduling_observation']['exit_collected_by_preparer']is False and 'Deferred exclusively' in can['scheduling_observation']['latest_serial_predecessor_binding'],'future serial gate')
 require(any('latest serial predecessor' in s and 'actually collected' in s for s in can['launch_prerequisites']),'latest actual predecessor required')
 require(any('9 GiB' in s and '16 GiB' in s for s in can['launch_prerequisites']),'fresh admission required')
 return True


validate(request,candidate,guard)
mutations=[]
def negative(label,change):
 req=copy.deepcopy(request);can=copy.deepcopy(candidate);g=guard
 changed=change(req,can,g)
 if changed is not None:g=changed
 try:validate(req,can,g)
 except (ValueError,AssertionError):mutations.append(label)
 else:raise AssertionError('accepted mutation: '+label)

for key in anchors:
 negative('anchor digest '+key,lambda r,c,g,k=key:r['references'][k].__setitem__('sha256','0'*64))
 negative('anchor path '+key,lambda r,c,g,k=key:r['references'][k].__setitem__('path',paths[k]+'.other'))
negative('extra unrelated runtime control',lambda r,c,g:r['extra_controls'].__setitem__('/opt/lean4-4.29.0/lib/lean/Init.olean','0'*64))
negative('missing extra control',lambda r,c,g:r['extra_controls'].pop(next(iter(r['extra_controls'])))and None)
negative('successful native acceptance',lambda r,c,g:r.__setitem__('successful_native_audit_run',True))
negative('invented successful receipt outputs',lambda r,c,g:c['failed_native_contract'].__setitem__('original_receipt_has_outputs',True))
negative('invented final memory',lambda r,c,g:c['failed_native_contract'].__setitem__('original_receipt_has_final_memory',True))
negative('shared lock scope omitted',lambda r,c,g:c['lock_scope'].__setitem__('outer_linux_job_acquires_shared_lock',False))
negative('old session treated as collected',lambda r,c,g:c['scheduling_observation'].__setitem__('exit_collected_by_preparer',True))
negative('wrong destination',lambda r,c,g:r.__setitem__('output_directory',DEST+'-wrong'))
for key in candidate['resource_policy']:
 negative('resource '+key,lambda r,c,g,k=key:c['resource_policy'].__setitem__(k,False if k=='sampling_is_not_a_hard_allocation_reservation'else 1))
negative('missing candidate runner input',lambda r,c,g:c['command_argv'].remove(str(CANDIDATE)))
negative('unguarded child',lambda r,c,g:c['child_command_argv'].__setitem__(1,'-B'))
# Rebind all guard byte pins/argv when testing semantic raw-buffer substitutions,
# so rejection is not merely a stale digest mismatch.
def guard_mutation(r,c,g,old,new):
 revised=g.replace(old,new);require(revised!=g,'mutation absent')
 digest=h(revised.encode());c['guard']['sha256']=digest;c['command_inputs_sha256'][str(GUARD)]=digest
 c['command_argv']=[revised if x==g else x for x in c['command_argv']]
 c['child_command_argv']=[revised if x==g else x for x in c['child_command_argv']]
 return revised
negative('same-buffer compile reopened',lambda r,c,g:guard_mutation(r,c,g,'compile(raw,','compile(script.read_bytes(),'))
negative('optimization switched on',lambda r,c,g:guard_mutation(r,c,g,'optimize=0','optimize=1'))
negative('path injection added',lambda r,c,g:guard_mutation(r,c,g,'raw = script.read_bytes()','sys.path.insert(0, str(script.parent))\nraw = script.read_bytes()'))
# The seven actual runtime payloads and installed Python are not opened here.
receipt=jload(CLOUD/'evidence/native-conagua-default-failure-v1/receipt.json',anchors['receipt'])
assert receipt['status']=='command_failed'and receipt['exit_code']==1 and 'outputs'not in receipt and 'final-memory.json'not in receipt['evidence_files']
for p,digest in list(checked.items()):assert h(Path(p).read_bytes())==digest
report={'schema':'native_conagua_failure_preservation_request_independent_static_checks_v4',
 'status':'passed_source_metadata_and_finite_mutations_only','positive_exact_candidate_passed':True,
 'negative_cases':mutations,'negative_case_count':len(mutations),'request_references':12,'extra_controls':4,
 'runner_explicit_input_pins':9,'runner_input_paths_including_candidate':10,'runner_expected_outputs':4,
 'real_frozen_runner_argparse_only_checked':True,'preserver_full_module_imported_or_run':False,
 'guard_or_runner_executed':False,'pure_lexical_functions_only_extracted':True,'runtime_payloads_or_installed_python_read':False,
 'process_tree_prefix_archive_lock_or_job_touched':False,'checked_files':checked,
 'latest_serial_gate_and_live_admission_checked':False,'actual_execution_authorized':False,
 'build_integrity_accepted':False,'successful_native_audit_run':False,'proof_acceptance':False,'full_port_complete':False}
with(HERE/'checks.json').open('x')as out:json.dump(report,out,indent=2,sort_keys=True);out.write('\n')
print(json.dumps({'status':report['status'],'negative_cases':len(mutations),'checked_files':len(checked),'full_port_complete':False}))
