from pathlib import Path
import json,hashlib,subprocess,time,re,os
w=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight')
r=w/'port';n=w/'.proof-native';b=n/'build';prefix=n/'opam/conleche-native'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for kind in ['new','order','frozen','extra','prior-verified']:
 subprocess.run(['docker','cp','conleche-fidelity-audit:/tmp/conleche-main4293-'+kind+'.json',str(n/('main4293-'+kind+'.json'))],check=True)
load=lambda k:json.loads((n/('main4293-'+k+'.json')).read_text())
mods=load('new');order=load('order');frozen=load('frozen');extra=load('extra');prior=load('prior-verified')
assert len(mods)==10 and len(order)==4293 and len(frozen)==4295 and len(extra)==2
previous=json.loads((r/prior['checkpoint']).read_text());assert sha(r/prior['checkpoint'])==prior['checkpoint_sha256']
objects=load('native-new-objects');assert set(objects)==set(mods)
all_objects={**previous['objects'],**objects};assert len(all_objects)==4293
def check():
 for p,h in {**previous.get('transcription_files',{}),**frozen,**extra}.items():assert sha(r/p)==h,p
 for name,pair in all_objects.items():
  assert sha(r/'rocq'/(name+'.v'))==pair['source_sha256'],name
  for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(b/(name+ext))==pair[key],(name,ext)
 old='/usr/lib/aarch64-linux-gnu/ocaml/5.4.1/coq/'
 for path,h in previous['installed_library_inventory'].items():
  assert path.startswith(old),path
  assert sha(n/'linux-coqlib'/path[len(old):])==h,path
 provenance=json.loads((r/'verification/logs/rocq-native-toolchain-checkpoint.json').read_text())
 for p,h in provenance['native_artifact_sha256'].items():assert sha(Path(p))==h,p
check()
for name in ['emit_rocq_usage.py','emit_rocq_nat_pins.py']:
 subprocess.run(['python3',str(r/'verification'/name),'--check'],check=True)
env=dict(os.environ,PATH=str(prefix/'bin')+os.pathsep+os.environ['PATH'],OCAMLPATH=str(prefix/'lib'),
         ROCQRUNTIMELIB=str(prefix/'lib/rocq-runtime'),CAML_LD_LIBRARY_PATH=str(prefix/'lib/stublibs'),OCAMLRUNPARAM='o=20')
cmd=[str(prefix/'bin/coqchk'),'-silent','-o','-coqlib',str(n/'linux-coqlib'),'-R',str(b),'ConLeche',
     'Stdlib.Arith.PeanoNat','Corelib.ssr.ssrunder']+[x for m in mods for x in ['-norec','ConLeche.'+m]]
log=r/'verification/logs/rocq-controlled-next-ready-prefix-closure-target-kernel.log'
peak=0;min_free=100;start=time.monotonic()
with log.open('w')as out:
 out.write('All4295 frozen inputs,2 new provenance inputs,4293 source/object pairs and703 exact Linux libraries verified.\n')
 out.write('Independent native kernel; exact4283 previously audited dependencies reused; all10 new targets checked.\n')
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
 print('MAIN4293_NATIVE_KERNEL_CHECKER_EXIT=0; resource hold may be released',flush=True)
 check()
 text=log.read_text()
 for label in ['Axioms:','Constants/Inductives relying on type-in-type:','Constants/Inductives relying on unsafe (co)fixpoints:','Inductives whose positivity is assumed:']:
  assert re.search(re.escape(label)+r'\s*<none>',text),label
 assert not re.search(r'(^|\n)(?:Error:|Fatal error:|RESOURCE STOP)',text)
 elapsed=round(time.monotonic()-start,2)
 out.write(f'MAIN4293_KERNEL_AUDIT exit=0 seconds={elapsed} peakKiB={peak}\nNative minimum system memory free percentage={min_free}\n')
(n/'main4293-audited-new-objects.json').write_text(json.dumps(objects,indent=2)+'\n')
subprocess.run(['docker','cp',str(n/'main4293-audited-new-objects.json'),'conleche-fidelity-audit:/tmp/conleche-main4293-audited-new-objects.json'],check=True)
print('MAIN4293 native kernel audit and all identity rechecks passed',elapsed,peak,min_free,flush=True)
