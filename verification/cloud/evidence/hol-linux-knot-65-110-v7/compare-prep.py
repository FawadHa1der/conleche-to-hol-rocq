from pathlib import Path
import json, hashlib,sys
import datetime as dt
root=Path('/workspace/.proof-native')
ev=Path('verification/cloud/evidence')
name='hol-linux-knot-65-110-v7'
def sha(p):
 with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def load(p):
 return json.loads(p.read_bytes())
def setup(n):
 b=root/n
 r=load(b/'knot-result.json')
 prep=r['commands'][:-1]
 measures=[]
 for row in prep:
  file=Path(row['attempt'])/'receipt.json'
  assert sha(file)==row['receipt_sha256']
  c=load(file)
  assert c['exit_code']==0 and c['status']=='command_passed_not_proof_accepted'
  assert c['command']==row['command'] and set(c['outputs'])==set(c['expected_outputs'])
  assert c['outputs'] or row['label']=='ocamlobjinfo'
  measures.append(c)
 out=[Path(o).name for c in measures for o in c['expected_outputs']]
 assert len(set(out))==len(out)==101
 return out,dict(command_count=len(prep),total_input_entries=sum(len(m['inputs']) for m in measures),
   total_command_seconds=sum(m['elapsed_seconds'] for m in measures),output_count=len(out))
old='hol-linux-knot-65-110-v6'
before,v6=setup(old)
now,v7=setup(name)
assert before==now
print(json.dumps(dict(previous=v6,current=v7,ordered_output_names_equal=True,
 proof_acceptance=False,full_port_complete=False),indent=2))
