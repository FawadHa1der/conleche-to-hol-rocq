from pathlib import Path
import subprocess,sys
R=Path(__file__).resolve().parents[1]
label=sys.argv[1];mods=sys.argv[2:]
order=subprocess.check_output(['docker','exec','conleche-fidelity-audit','python3','/work/port/verification/hol_forward_candidate_deps.py']+mods,text=True).split()
p=R/'verification/logs'/('hol-'+label+'.log');assert not p.exists()
with p.open('w')as f:q=subprocess.run(['docker','exec','conleche-fidelity-audit','python3','/work/port/verification/hol_forward_candidate_fork.py']+order,stdout=f,stderr=subprocess.STDOUT)
print('SMALL TARGET',q.returncode,str(p));raise SystemExit(q.returncode)
