set -euo pipefail
d=verification/cloud/evidence/agua-worker-nstr-entry-v3
python3 -B - <<'PY'
import re,pathlib,json,hashlib
old=pathlib.Path('/workspace/.proof-native/agua-worker-nstr-entry-v2')
src=pathlib.Path('rocq')
d=pathlib.Path('verification/cloud/evidence/agua-worker-nstr-entry-v3')
count=0
for m in json.loads((d/'retry-plan.json').read_bytes())['reparsed']:
 f=m+'.v'
 a,b=[(p/f).read_text() for p in (old,src)]
 if m.startswith('X64'):
  def terms(s):
   prefix, tail=s.split('Print Assumptions ',1)
   names=[n for part in tail.split('Print Assumptions ') for n in part.strip().removesuffix('.').split()]
   assert all(re.fullmatch(m+r'\.[A-Za-z0-9_]+',n) for n in names)
   return prefix,names
  assert terms(a)==terms(b) and b.count('Print Assumptions ')==1
  print(m,*terms(b)[1]);count+=len(terms(b)[1])
 else:
  assert m=='AguaLPendingTempListProducers' and re.sub(r'\bStep([A-G])\b',r'\1',b)==a
print(count,'names unchanged in nine x64 files')
print('proof_acceptance=false full_port_complete=false')
PY
