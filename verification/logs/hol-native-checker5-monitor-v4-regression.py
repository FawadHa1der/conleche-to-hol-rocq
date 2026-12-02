"""Read-only regression checks for the exact warm-v4 process-presence function.
No top-level runner code, ps command, FIFO, compiler or proof is executed.
"""
from pathlib import Path
import ast,hashlib,json,subprocess
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
p=L/'hol-native-checker5-warm-v4.py'
assert hashlib.sha256(p.read_bytes()).hexdigest()=='5dbcce90a3f410285a1f4089f1806eaca14508aeb378a96cdf9e048fd92c2d75'
s=p.read_text()
# Focused state-transition checks run only the parsed pure monitor function.
node=next(x for x in ast.parse(s).body if isinstance(x,ast.FunctionDef)and x.name=='present')
code=compile(ast.Module(body=[node],type_ignores=[]),str(p),'exec')
ident={'pid':10,'pgid':10,'start_lstart':'same birth','command':'same command'}
cases=[]
def check(name,sequence,identity_result,expected):
 q=list(sequence);calls=[]
 def rows():
  assert q,'unexpected extra process read';x=q.pop(0);calls.append(x);return x
 def identity(pid):
  if isinstance(identity_result,Exception):raise identity_result
  return identity_result
 ns={'rows':rows,'identity':identity,'subprocess':subprocess};exec(code,ns)
 try:answer=ns['present'](ident);actual=answer
 except (AssertionError,subprocess.CalledProcessError):actual='reject'
 assert actual==expected,(name,actual,expected)
 cases.append({'case':name,'expected':expected,'observed':actual,'process_samples':len(calls),'passed':True})
r=[{'pid':10}]
check('stable_authenticated_process',[r],ident,True)
check('absent_twice',[[],[]],None,False)
check('original_exit_between_process_and_identity_samples',[r,[],[]],AssertionError(),False)
check('ps_identity_exit_race',[r,[],[]],subprocess.CalledProcessError(1,['ps']),False)
check('identity_mismatch_never_reclassified',[r],dict(ident,command='different'),'reject')
check('PID_reappears_after_first_absence',[[],r],None,'reject')
check('PID_reappears_after_identity_disappearance',[r,[],r],AssertionError(),'reject')
check('identity_failure_while_PID_still_present',[r,r],AssertionError(),'reject')
report={'status':'monitor_present_race_cases_passed_no_process_or_proof_launched','runner':str(p),'runner_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'method':'Parse only present function from exact proposed runner; inject bounded process/identity snapshots for original race and mismatch/reuse cases. No runner top-level, process command, FIFO or proof is executed.','cases':cases,'old_success_gate':'Every accepted replay additionally requires old child EXIT0, PASS, READY, no active file and new READY; original strict final identity/baseline/export checks remain.'}
print(json.dumps(report,indent=2))
