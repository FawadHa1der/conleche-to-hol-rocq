"""Root serial launch of the reviewed generation7 preservation worker."""
import ast,datetime,hashlib,json,os,re,shutil,signal,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';H=C/'evidence/persistent-string-promotion-generation7-preservation-source-v1'
O=C/'evidence/persistent-string-promotion-generation7-preservation-actual-v1'
REVIEW=C/'persistent-string-promotion-generation7-preservation-root-source-review-v1.json'
PY=Path('/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12')
checked={}
def need(v,m):
 if not v:raise RuntimeError(m)
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def ident(s):return tuple(getattr(s,'st_'+k)for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns'))
def bound(p,h=None):
 p=Path(p);need(p.is_absolute()and p.resolve(strict=True)==p,'canonical input')
 for a in p.parents:need(stat.S_ISDIR(a.lstat().st_mode)and a.resolve(strict=True)==a,'real ancestor')
 s=p.lstat();need(stat.S_ISREG(s.st_mode)and s.st_nlink==1,'single-link file')
 b=p.read_bytes();need(ident(s)==ident(p.lstat()),'input changed')
 digest=hashlib.sha256(b).hexdigest();need(h is None or digest==h,'changed '+str(p));checked[str(p)]=digest;return b
def doc(p,h=None):return json.loads(bound(p,h))
def save(name,d):
 with (O/name).open('x')as f:json.dump(d,f,indent=2,sort_keys=True,allow_nan=False);f.write('\n');f.flush();os.fsync(f.fileno())
def fresh(p):need(not os.path.lexists(p)and p.parent.resolve(strict=True)==p.parent,'exclusive fresh destination')
def main():
 need(len(sys.argv)==3 and Path(sys.argv[1])==REVIEW,'exact reviewed root disposition')
 need(sys.flags.isolated and sys.flags.ignore_environment and sys.flags.no_user_site and not sys.flags.optimize and sys.dont_write_bytecode,'isolated runtime')
 need(Path(sys.executable).resolve()==PY,'selected interpreter')
 bound(PY,'fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7')
 for n,v in os.environ.items():need(not v or not(n in ('PYTHONPATH','PYTHONHOME','PYTHONSTARTUP','PYTHONOPTIMIZE','COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM','GLIBC_TUNABLES')or n.startswith(('LD_','DYLD_'))),'active override '+n)
 review=doc(REVIEW,sys.argv[2]);need(review['issuer']=='root'and review['actual_preservation_authorized_after_fresh_serial_admission']is True and review['proof_acceptance']is False and review['full_port_complete']is False,'root source authorization')
 for p,h in review['checked_files'].items():bound(p,h)
 need(checked[str(Path(__file__))]==review['checked_files'][str(Path(__file__))],'root launcher pinned')
 recipe=doc(H/'launch-recipe.json',review['checked_files'][str(H/'launch-recipe.json')])
 for p,h in recipe['exact_input_sha256'].items():bound(p,h)
 history=doc(recipe['history']['path'],recipe['history']['sha256'])
 need(len(history['leaders'])==703 and len(history['required_absent_pids'])==64,'complete703/64 history')
 need(history['required_absent_pids']==recipe['future_root_admission']['all_required_control_pids'],'control union differs')
 policy=recipe['policy'];need(policy=={'lock':'/workspace/.proof-linux/proof.lock','reserve_bytes':7*2**30,'rss_cap_bytes':2*2**30,'sampling_seconds':0.1,'timeout_seconds':600},'unchanged archive policy')
 loader=bound(recipe['loader']['path'],recipe['loader']['sha256']).decode()
 expected=[str(PY),'-I','-B','-c',loader,recipe['worker']['path'],recipe['worker']['sha256']]
 need(recipe['worker_command_argv']==expected and recipe['cwd']==str(R),'exact worker dispatch')
 D=Path(recipe['destination']);J=Path(recipe['job_evidence_root']);outputs=[Path(p)for p in recipe['expected_output_paths']]
 need(D==C/'evidence/persistent-string-promotion-failure-v7' and J==Path('/workspace/.proof-native/persistent-string-promotion-generation7-preservation-jobs-v1'),'exclusive reviewed destinations')
 need(outputs==[D/n for n in ('inventory-before.json','inventory-after.json','whole-failed-generation.tar.gz','archive-manifest.json')],'complete expected outputs')
 for p in (O,D,J):fresh(p)
 scanpath=C/'evidence/launch-persistent-string-promotion-actual-v9.py'
 source=bound(scanpath,'c56b5ef1ceab031936659f1c95c5d086150a3127f5d7303032e373a3fcfa9a6f')
 tree=ast.parse(source);names={'require','integer','utc','parse_proc_stat','validate_leader','scan_groups'}
 nodes=[x for x in tree.body if isinstance(x,ast.FunctionDef)and x.name in names];need({x.name for x in nodes}==names and len(nodes)==len(names),'exact scanner functions')
 ns={'Path':Path,'datetime':datetime,'re':re};exec(compile(ast.Module(body=nodes,type_ignores=[]),str(scanpath),'exec',dont_inherit=True,optimize=0),ns)
 runnerpath=Path(recipe['runner']['path']);raw=bound(runnerpath,recipe['runner']['sha256'])
 rn={'__name__':'reviewed_preservation_runner','__file__':str(runnerpath)};exec(compile(raw,str(runnerpath),'exec',dont_inherit=True,optimize=0),rn)
 O.mkdir();save('launch-start.json',{'schema':'promotion_generation7_preservation_start_v1','recorded_utc':now(),'launcher_pid':os.getpid(),'root_review_sha256':sys.argv[2],'proof_acceptance':False,'full_port_complete':False})
 started=now();outcome={'schema':'promotion_generation7_preservation_outer_outcome_v1','started_utc':started,'outer_exit_code':1,'status':'precommand_refused','command_argv':expected,'attempt':None,'receipt_sha256':None,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
 try:
  try:scan=ns['scan_groups'](history['leaders'])
  except Exception as e:
   if hasattr(e,'scan_report'):save('scan-refusal.json',e.scan_report)
   raise
  save('group-absence.json',scan)
  need(not(set(history['required_absent_pids'])&{x['pid']for x in scan['observations']}),'prior control present')
  memory=rn['memory_sample']();disk=shutil.disk_usage('/workspace').free
  need(memory['effective_headroom_bytes']>=9*2**30 and disk>=2*2**30,'fresh resource admission')
  bypid={x['pid']:x for x in scan['observations']};ancestry=[];pid=os.getpid();seen=set()
  while pid in bypid and pid not in seen:seen.add(pid);ancestry.append(bypid[pid]);pid=bypid[pid]['ppid']
  need(ancestry and ancestry[0]['pid']==os.getpid(),'current launcher observed')
  save('preflight.json',{'schema':'promotion_generation7_preservation_preflight_v1','recorded_utc':now(),'checked_inputs':checked,'memory':memory,'disk_free_bytes':disk,'group_absence':scan,'required_absent_pids':history['required_absent_pids'],'launcher_observed_ancestry':ancestry,'command_argv':expected,'root_serial_slot_assigned':True,'policy':policy,'proof_acceptance':False,'full_port_complete':False})
  inputs=sorted(set(checked)|set(recipe['exact_input_sha256'])|{str(REVIEW),str(Path(__file__)),str(O/'preflight.json'),str(O/'launch-start.json'),str(O/'group-absence.json')})
  def interrupted(signum, frame):
   raise InterruptedError(f'received signal {signum}')
  signal.signal(signal.SIGTERM, interrupted)
  attempt,receipt=rn['run'](expected,R,J,[Path(p)for p in inputs],outputs,600,2*2**30,7*2**30,lock=Path(policy['lock']),interval=0.1)
  code=0 if receipt['status']=='command_passed_not_proof_accepted' else 1
  outcome.update(outer_exit_code=code,status='command_passed_not_proof_accepted'if code==0 else'preservation_failed',attempt=str(attempt),receipt_sha256=hashlib.sha256((attempt/'receipt.json').read_bytes()).hexdigest(),runner_status=receipt['status'])
 except Exception as error:
  outcome.update(error_type=type(error).__name__,error=str(error))
 outcome['finished_utc']=now();save('outer-outcome.json',outcome);print(json.dumps(outcome,sort_keys=True));return outcome['outer_exit_code']
if __name__=='__main__':sys.exit(main())
