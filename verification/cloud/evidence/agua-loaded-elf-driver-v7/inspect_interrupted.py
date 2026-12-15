import json,sys
from pathlib import Path
sys.path.insert(0,'verification/cloud')
import rocq_incremental as inc
from rocq_incremental import fresh,need,sha
b=Path('/workspace/.proof-native/agua-loaded-elf-driver-v7')
p=Path('verification/cloud/evidence')/b.name
a=b/'evidence/20261215T171327-abd180b29c904625bf73948eebb52fcc'
r=json.loads((a/'request.json').read_bytes())
d=json.loads((b/'identity.json').read_bytes())
order,entries,targets=inc.validate_plan(json.loads((p/'plan.json').read_bytes()),json.loads((p/'pins.json').read_bytes()))
for f in ('plan','pins'):need(sha(p/(f+'.json'))==sha(b/('source-'+f+'.json')),f)
fresh.verify_policy(r,inc.policies('agua-elf'))
files=[b/(n+ext) for n in order for ext in ('.v','.vo')]+list((b/'controls').iterdir())+[b/f for f in ('source-plan.json','source-pins.json','identity.json')]
need({str(f):sha(f) for f in files}==r['inputs'],'inputs')
need(all(sha(b/(k+'.v'))==m['sha256']==sha(Path(m['path'])) for k,m in entries.items()),'source')
need(r['command']==[str(b.parent/'opam/conleche-linux/bin/coqchk'),'-silent','-o','-R','.','ConLeche','ConLeche.AguaLELFChecker'],'command')
need(r['cwd']==str(b) and r['executable']['sha256']==d['tool_sha256']['coqchk']==sha(Path(r['command'][0])),'executable')
need(sha(Path('verification/cloud/linux_job.py'))==r['runner_sha256'],'runner')
need(not (b/'result.json').exists() and not (a/'receipt.json').exists() and not (a/'command.log').stat().st_size,'check for completed audit')
print('verified request',sha(a/'request.json'),len(files),'inputs',len(order),'modules',targets)
peak=0
low=2**100
t=-1
with (a/'samples.jsonl').open() as inp:
 for i,l in enumerate(inp,1):
  z=json.loads(l)
  need(z['elapsed_seconds']>=t,'order')
  t=z['elapsed_seconds']
  peak=max(peak,sum(m['rss_bytes'] for m in z['members']))
  low=min(low,z['memory']['effective_headroom_bytes'])
print('samples',i,'reported peak group RSS',peak,'minimum headroom',low)
print('last observation',z['memory']['utc'],round(t,3),'seconds',z['members'])
print('no kernel receipt, no driver result, empty kernel log')
print('recursive_kernel_checked=false full_port_complete=false')
