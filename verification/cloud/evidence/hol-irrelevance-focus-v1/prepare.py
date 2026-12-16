import re,hashlib,json
from pathlib import Path
import sys
if not __debug__:
  raise RuntimeError("Enable assertions")
sys.path.insert(0,str(Path.cwd()))
from diagnose_hol_114_116 import prepare
before=None
for folder in ('irrel-b-next','irrel-b-direct'):
  path=Path(folder).resolve()
  _,units,trial=prepare('116',True,path)
  assert len(trial['targets'])==17 and trial['prerequisite_proofs']==87
  assert trial['proof_acceptance'] is trial['full_port_complete'] is False
  print(folder,len(trial['targets']),'exports,',trial['prerequisite_proofs'],'prerequisites')
  for ml in sorted(path.glob('*.ml')):
    print(ml.name,hashlib.sha256(ml.read_bytes()).hexdigest())
  ml=(path/'source_cached_proof_irrelevance.ml').read_text()
  claims=re.findall(r'let ([A-Z0-9_]+) = (?:new_definition|prove)\s*\(?`([^`]+)`',ml)
  assert len(claims)==16
  events=trial['events']
  expected=181 if folder=='irrel-b-next' else 186
  label=f'Source_cached_proof_irrelevance:{expected}:SOURCE_CACHED_PROOF_IRREL_SIMULATION'
  assert events.count(label)==1
  table=f'Source_cached_proof_irrelevance:{expected+41}:source_cached_proof_irrelevance_theorems'
  assert events.count(table)==1
  labels=[tag.split(':')[-1] if tag in (label,table) else tag for tag in events]
  print(len(events),'markers, final simulation starts on line',expected)
  row=(claims,trial['prerequisite_sha256'],labels,trial['targets'])
  if before is not None:
    assert row==before
  before=row
print('Both tactics retain all 16 declarations and the same theorem order. No HOL execution.')
