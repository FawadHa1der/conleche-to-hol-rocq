"""Compare the three revised scripts with the previous joint selection and checker body."""
from pathlib import Path
import re
import sys
import json
import hashlib

if not __debug__:
    raise RuntimeError('Enable assertions')
here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1]))
from rocq_plan_delta import unpack
cache=Path('/workspace/.proof-native/linux-generated')
if not __debug__: raise RuntimeError('Enable assertions')
sources = {}
ids = {}
units = {}
for p in cache.glob('AguaCheckerSourcePart*.v'):
 text=p.read_text()
 for i,l in re.findall(r'Definition AguaCheckerSourceFn(\d+) .*\n(.*)',text):
  units[int(i)]=p.stem[-3:]
  sources[int(i)] = re.sub(r'(?:AguaL\.|X64CompilerBin\.|X64Words\.|%nat|%Z)','',l).strip()
 for n,i in re.findall(r'\("([^"]+)",AguaCheckerSourceFn(\d+)\)',text):
  ids[n]=int(i)
def fn(n):return sources[ids[n]]
assert len(ids)==1819

base = (here.parent / 'agua-elf-request-rows-v1/plan.json').read_bytes()
plan = json.loads(unpack(base, json.loads((here / 'delta.json').read_bytes()))[0])
before = Path('/workspace/.proof-native/agua-ordered-workers-v2')
r = here.parents[3] / 'rocq'
for suffix in ('Lengths', 'Tables', 'Record'):
 p = Path('AguaLPendingBlock' + suffix + '.v')
 src = (before / p).read_text()
 draft = (r / p).read_text()
 assert hashlib.sha256(draft.encode()).hexdigest() == plan['modules'][p.stem]['sha256']
 def signature(s):
  return re.findall(r'^(?:Lemma|Theorem|Definition|From ConLeche Require Import|Print Assumptions) .*?\.(?=\s|$)',s,re.S|re.M)
 assert signature(src)==signature(draft),p
 assert draft.count('Proof.')==draft.count('Qed.')
 assert not re.search(r'\b(Admitted|admit|Axiom|Axioms|Parameter|Conjecture|Abort|exact_no_check|vm_cast_no_check|native_cast_no_check|unshelve)\b',draft)
 for l,h in ('()','{}','[]'):assert draft.count(l)==draft.count(h),p
 print('statements unchanged:',p)
text=(r/'AguaLPendingBlockRecord.v').read_text()
indices=list(map(int,re.findall(r'(\d+)%nat',text.split('(pass_fields [')[1].split(']')[0])))
assert indices==list(range(1,19))
chain='(Return [(Var 19)])'
for i in reversed(indices):chain=f'(Seq (St64 200 (Binary BAdd (Var 19) (Const (W {i}))) (Var {i})) {chain})'
assert fn('check_block_pass_rec')==f'(Seq (Call [19] "iw_alloc" [(Const (W 19))]) (Seq (St64 200 (Var 19) (Var 0)) {chain})).'
metadata=fn('check_struct_proj_table')
assert metadata.count('(Return ')==1 and '(Return [(Var 10)])' in metadata
assert metadata.count('(St64 136 ')==13
assert not any(x in metadata for x in ('(Assign ', '(While ', '(Break ', '(St8 ' ))
assert len(re.findall(r'\(Call \[([^\]]*)\]',metadata))==9
for dest in re.findall(r'\(Call \[([^\]]*)\]',metadata):
 assert '10' not in dest.split(';')
print('pass record fields and metadata return local match the generated program')
