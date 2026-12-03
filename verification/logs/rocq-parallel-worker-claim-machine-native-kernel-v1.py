from pathlib import Path
import argparse,json,hashlib,subprocess,time,re,os,sys
w=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight')
r=w/'port';n=w/'.proof-native';b=n/'build';prefix=n/'opam/conleche-native'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
parser=argparse.ArgumentParser();mode=parser.add_mutually_exclusive_group(required=True)
mode.add_argument('--review-only',action='store_true');mode.add_argument('--audit',action='store_true')
args=parser.parse_args()
proposal_path=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/rocq-parallel-worker-claim-machine-native-audit-proposal-v1.json')
proposal=json.loads(proposal_path.read_text());assert proposal['helper_sha256']==sha(Path(__file__))
assert sha(proposal['predecessor_helper'])==proposal['predecessor_helper_sha256']
assert sha(proposal['predecessor_proposal'])==proposal['predecessor_proposal_sha256']
assert sha(proposal['metadata_generator'])==proposal['metadata_generator_sha256']
assert sha(sys.executable)==proposal['python_executable']['sha256']
for key,value in proposal['inherited_relevant_variables_expected'].items():assert os.environ.get(key)==value,(key,os.environ.get(key),value)
previous=json.loads((r/proposal['prior_checkpoint']).read_text());assert sha(r/proposal['prior_checkpoint'])==proposal['prior_checkpoint_sha256']
assert previous['module_count']==len(previous['objects'])==4432 and previous['assumption_categories']=='all four empty'
mods=proposal['new_modules'];objects=proposal['new_objects'];assert mods==list(objects)==['SourcePromiseSelectedQueuePrimitives', 'SourcePromiseSelectedCursorPrimitives', 'SourceParallelWorkerClaimMachine', 'SourceParallelWorkerClaimAllocation', 'SourceParallelWorkerClaimObservation', 'SourceParallelWorkerCursorAlignment', 'SourceParallelWorkerRecordAvailability', 'SourceParallelWorkerCounterAvailability']
assert not set(mods)&set(previous['objects']);all_objects={**previous['objects'],**objects};assert len(all_objects)==4440
assert proposal['guards']=={'seconds':600,'rss_kib':12582912,'host_memory_free_percentage_floor':20,'sampling_seconds':0.5}
assert proposal['actual_free_kib_admission_floor']is None
assert proposal['final_recursive_audit_required']and previous['final_recursive_audit_required']and not proposal['full_port_complete']
assert proposal['fully_recursive_audited_module_count']==previous['fully_recursive_audited_module_count']==3299
def check():
 merged={}
 for table in [previous.get('transcription_files',{}),previous['files'],proposal['evidence_files']]:
  for path,h in table.items():
   assert path not in merged or merged[path]==h,path
   merged[path]=h
 for path,h in merged.items():assert sha(r/path)==h,path
 for name,pair in all_objects.items():
  assert sha(r/'rocq'/(name+'.v'))==pair['source_sha256'],name
  for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(b/(name+ext))==pair[key],(name,ext)
 for name,pair in objects.items():
  for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(Path(proposal['successful_source_object_snapshot'])/(name+ext))==pair[key]
  row=proposal['firstcheck_records'][name];fpath=Path(row['receipt']);assert sha(fpath)==row['receipt_sha256'];f=json.loads(fpath.read_text())
  assert f['helper_exited_and_reaped']and f['helper_exit_code']==row['overall_helper_exit_code']and name in f['passed_modules']
  assert f['outputs'][name]=={'.v':pair['source_sha256'],'.vo':pair['object_sha256']}
  assert f['guard_policy']=={'per_compiler_seconds':300,'compiler_rss_kib':12582912,'system_memory_free_percentage_floor':20,'actual_free_kib_admission_floor':None,'OCAMLRUNPARAM':'o=1'}
  assert sha(row['log'])==row['log_sha256']and sha(row['stdoutstderr'])==row['stdoutstderr_sha256']
  match=re.search(r'^BUILD '+re.escape(name)+r'\n(?:(?!^BUILD ).)*?^EXIT 0 seconds ([0-9.]+) peakKiB (\d+) native_min_free_percentage (\d+)$',Path(row['log']).read_text(),re.M|re.S);assert match
  assert(float(match[1]),int(match[2]),int(match[3]))==(row['module_seconds'],row['module_peak_rss_kib'],row['module_minimum_memory_free_percentage'])
 old='/usr/lib/aarch64-linux-gnu/ocaml/5.4.1/coq/';assert len(previous['installed_library_inventory'])==703
 for path,h in previous['installed_library_inventory'].items():assert path.startswith(old)and sha(n/'linux-coqlib'/path[len(old):])==h,path
 provenance_path=r/proposal['native_provenance'];assert sha(provenance_path)==proposal['native_provenance_sha256']
 provenance=json.loads(provenance_path.read_text());assert len(provenance['native_artifact_sha256'])==3705
 for path,h in provenance['native_artifact_sha256'].items():assert sha(path)==h,path
 assert sha(proposal['native_checker']['path'])==proposal['native_checker']['sha256']
check()
env=dict(os.environ,**proposal['native_environment'])
assert env['OCAMLRUNPARAM']=='o=20'
cmd=[str(prefix/'bin/coqchk'),'-silent','-o','-coqlib',str(n/'linux-coqlib'),'-R',str(b),'ConLeche',
     'Stdlib.Arith.PeanoNat','Corelib.ssr.ssrunder']+[x for m in mods for x in ['-norec','ConLeche.'+m]]
assert cmd==proposal['command']
if args.review_only:
 print('MAIN4440_METADATA_ONLY_PASS:4432 exact prior pairs+8 preserved local-pass pairs;703 libraries;3705 runtime; no compiler or checker launched',flush=True)
 raise SystemExit(0)
for name in ['emit_rocq_usage.py','emit_rocq_nat_pins.py']:
 subprocess.run(['python3',str(r/'verification'/name),'--check'],check=True)
log=r/proposal['kernel_log']
assert not log.exists() and not Path(proposal['audit_receipt']).exists() and not Path(proposal['audited_objects_output']).exists()
peak=0;min_free=100;start=time.monotonic()
with log.open('x')as out:
 out.write('All4440 source/object pairs, preserved firstcheck/failure evidence and703 exact Linux libraries verified.\n')
 out.write('Independent native kernel; exact4432 previously audited dependencies reused; all8 new targets checked. Objects are successful firstchecks, not a new controlled rebuild.\n')
 out.write('OCAMLRUNPARAM=o=20; RSS stop threshold12582912KiB; host free-memory percentage floor20.\n')
 out.write('COMMAND '+json.dumps(cmd)+'\n');out.flush()
 subprocess.run(['/bin/ps','-o','rss=','-p',str(os.getpid())],check=True,capture_output=True)
 p=subprocess.Popen(cmd,cwd=b,env=env,stdout=out,stderr=out)
 stopped=False;monitor_error=None
 try:
  while p.poll()is None:
   time.sleep(.5)
   sample=subprocess.run(['/bin/ps','-o','rss=','-p',str(p.pid)],capture_output=True,text=True)
   if sample.returncode or not sample.stdout.strip():
    if p.poll()is None:raise RuntimeError('RSS sampling failed for a live checker: '+sample.stderr.strip())
    break
   rss=int(sample.stdout.strip());peak=max(peak,rss)
   pressure=subprocess.check_output(['/usr/bin/memory_pressure','-Q'],text=True)
   free=int(re.search(r'free percentage: (\d+)%',pressure).group(1));min_free=min(min_free,free)
   if rss>12582912 or free<20 or time.monotonic()-start>600:
    out.write(f'RESOURCE STOP rssKiB {rss} system_memory_free_percentage {free}\n');out.flush();stopped=True;break
 except BaseException as exception:
  monitor_error=repr(exception);out.write('MONITOR ERROR '+monitor_error+'\n');out.flush()
 finally:
  if p.poll()is None:
   p.terminate()
   try:p.wait(timeout=13)
   except subprocess.TimeoutExpired:p.kill();p.wait()
  code=p.wait()
 if code or stopped or monitor_error:raise SystemExit(code or 1)
 out.flush()
 # Proof work is finished; the caller may release the other agents now.
 print('MAIN4440_NATIVE_KERNEL_CHECKER_EXIT=0; resource hold may be released',flush=True)
 check()
 text=log.read_text()
 for label in ['Axioms:','Constants/Inductives relying on type-in-type:','Constants/Inductives relying on unsafe (co)fixpoints:','Inductives whose positivity is assumed:']:
  assert re.search(re.escape(label)+r'\s*<none>',text),label
 assert not re.search(r'(^|\n)(?:Error:|Fatal error:|RESOURCE STOP)',text)
 elapsed=round(time.monotonic()-start,2)
 out.write(f'MAIN4440_KERNEL_AUDIT exit=0 seconds={elapsed} peakKiB={peak}\nNative minimum system memory free percentage={min_free}\n')
receipt={'status':'all8_new_targets_independently_kernel_checked_exact4432_audited_dependencies',
 'exit_code':0,'checker_exited_and_reaped':True,'all_four_assumption_categories_empty':True,
 'resource_stop':False,'monitor_error':None,'seconds':elapsed,'peak_rss_kib':peak,
 'minimum_host_memory_free_percentage':min_free,'guards':proposal['guards'],
 'command':cmd,'environment':proposal['native_environment'],
 'proposal_sha256':sha(proposal_path),'helper_sha256':sha(Path(__file__)),
 'kernel_log':proposal['kernel_log'],'kernel_log_sha256':sha(log),'new_objects':objects,
 'full_port_complete':False,'final_recursive_audit_required':True}
Path(proposal['audit_receipt']).write_text(json.dumps(receipt,indent=2)+'\n')
Path(proposal['audited_objects_output']).write_text(json.dumps(objects,indent=2)+'\n')
print('MAIN4440 native kernel audit and all identity rechecks passed; no Docker export or registration mutation',elapsed,peak,min_free,flush=True)
