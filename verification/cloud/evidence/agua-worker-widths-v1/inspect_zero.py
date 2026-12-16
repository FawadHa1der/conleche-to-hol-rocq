from pathlib import Path
from hashlib import sha256
import sys,re
base=Path(__file__).resolve().parents[4]
here=base/'rocq'
gen=Path('/workspace/.proof-native/linux-generated')
if not __debug__: raise RuntimeError('Enable assertions')

sys.path.insert(0,str(base/'verification/cloud'))
import rocq_dependencies as dep
for path in [here/'AguaLPendingZeroHandle.v',here/'AguaLPendingPhysicalZero.v']:
 txt=path.read_text()
 s=dep.uncomment(txt)
 assert s.count('Proof.')==s.count('Qed.') and txt.count('Print Assumptions')==1
 assert not re.search(r'\b(?:admit|Admitted|Abort|Axiom|Axioms|Hypothesis|Hypotheses|Parameter|Parameters|Conjecture|Unshelve)\b|Module\s+\w+\s*:=',s)
 assert all(line.rstrip()==line for line in txt.splitlines())
 stack=[]
 for pos,ch in enumerate(s):
  if ch in '([{':stack.append(ch)
  if ch in ')]}':
   assert stack.pop() == '([{'[')]}'.index(ch)], (path.name,s[:pos].count('\n')+1)
 assert not stack
 imports=dep.imports(path)
 for module in imports:
  assert any((root/(module+'.v')).is_file() for root in (here,base/'rocq',gen)),module
 for module,name in set(re.findall(r'\b(Agua\w+|ExportC|Source\w+|Cached\w+|X64Words)\.(\w+)',s)):
  if module==path.stem:continue
  assert module in imports,(module,path)
  ref=next(root/(module+'.v') for root in (here,base/'rocq',gen) if (root/(module+'.v')).exists())
  assert re.search(r'\b'+name+r'\b',ref.read_text()),(module,name)
 print(path.name,len(s.splitlines()),s.count('Qed.'),sha256(txt.encode()).hexdigest())

# All external checker constants and wrappers must be directly imported.
physical=here/'AguaLPendingPhysicalZero.v'
s=dep.uncomment(physical.read_text())
def locate(name):
 return next(root/(name+'.v') for root in (here,base/'rocq',gen) if (root/(name+'.v')).is_file())
refs={mod:dep.uncomment(locate(mod).read_text()) for mod in dep.imports(physical)}
for key in sorted(set(re.findall(r'\bchecker\w+',s))):
 defining=[m for m,text in refs.items() if re.search(r'(?:Lemma|Theorem|Definition|Corollary)\s+'+key+r'\b',text)]
 assert len(defining)==1,(key,defining)
print('Verified direct modules for all checker constants')
# Compare shared phase-A proof and worker reduction against current repository theorem scripts.
start='  unfold phaseA in Phase.'
stop='  subst preparedValues.'
def body(s,a,b): return s.split(a,1)[1].split(b,1)[0]
assert body(s,start,stop)==body(refs['AguaLPendingFrontend'],start,stop).replace('vs m','[marker count] m').replace('pinned','reservedState')
original=body(refs['AguaLPendingReady'].split('Theorem reduce input')[1], '  assert (Parse : Parsed input user).', 'Qed.')
updated=body(s.split('Theorem reduce input')[1], '  assert (Parse : Parsed input user).', 'Qed.')
assert original==updated.replace('AguaLPendingReady.', '').replace('AguaLPendingFrontend.ordered_handoff _ _ _ _ Small Hand','from_prepared _ _ _ _ Front').replace('split; [exact Zero|]. ','')
print('Shared phase A and worker proof scripts match their upstream derivations')
