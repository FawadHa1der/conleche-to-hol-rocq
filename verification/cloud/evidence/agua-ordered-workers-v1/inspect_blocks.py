"""Structural checks against generated checker AST. No compiler or prover use."""
from pathlib import Path
import re,sys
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

import hashlib
root=Path(__file__).resolve().parent
rocq=root.parents[3]/'rocq'
order='Push Lengths Tables Temps Record Split Pins Pairing Prepare Gen Sites Final'.split()
names=['AguaLPendingBlock'+x for x in order]
seen={}
arities={}
def read(unit):
 for d in root,rocq,cache:
  p=d/(unit+'.v')
  if p.is_file():return p.read_text()
 raise AssertionError(unit)
def clean(s):
 return re.sub(r'(?<=[\[;])\((Var[0-9]+|Const\(W[0-9]+\))\)(?=[\];])',r'\1',re.sub(r'\s+|AguaL\.|%nat|%Z','',s))
for unit in names:
 s=read(unit)
 for deps in re.findall(r'From ConLeche Require Import\s+([^.]+)\.',s):
  for dep in deps.split():
   read(dep)
   assert dep not in names or dep in seen
 for a,b in ('()','{}','[]'):
  assert s.count(a)==s.count(b),(unit,a)
 assert s.count('Proof.')==s.count('Qed.')
 assert s.count('Print Assumptions')==1
 assert not re.search(r'\b(Admitted|admit|Axiom|Axioms|Parameter|Conjecture|Abort|exact_no_check|vm_cast_no_check|native_cast_no_check|unshelve)\b',s)
 lemmas=re.findall(r'(?:Lemma|Theorem) (\w+)',s)
 for name in re.findall(r'\b'+unit+r'\.(\w+)',s.split('Print Assumptions')[1]): assert name in lemmas
 for label,args in re.findall(r'(?:Lemma|Theorem) (\w+) ([\w ]+) :',s):
  arities.setdefault(label,set()).add(len(args.split()))
 for fnm,index in re.findall(r'lookup AguaCheckerSourceProgram "([^"]+)" = Some AguaCheckerSourceFn(\d+)',s):
  assert ids[fnm]==int(index),(fnm,index)
  assert 'AguaCheckerSourcePart'+units[int(index)] in s
 for thm,body in re.findall(r'Theorem (\w+) fuel (.*?)Qed\.',s,re.S):
  match=re.search(r'run AguaCheckerSourceProgram fuel "([^"]+)"',body)
  if not match:continue
  fname=match[1]
  if fname in ('gen_rec_check_prep','gen_rec_check_pop_all'):continue
  generated=re.findall(r'Call \[[0-9;]+\] "([^"]+)"',fn(fname))
  called=re.findall(r'context \[run \?zzProg \?zzFuel "([^"]+)"',body)
  if fname=='sl_eq':generated=[]
  if fname in ('class_fe_r_go','class_recs_rules_ok_go','check_block_tables'):called=called[:len(generated)]
  if fname in ('block_split','check_block_tables'):assert sorted(called)==sorted(generated),(fname,called,generated)
  else:assert called==generated,(fname,called,generated)
  assert 'AguaCheckerSourceFn%04d body'%ids[fname] in body,(fname,'literal id')
  if fname not in ('sl_eq','check_block_tables_one','class_fe_r_go','class_recs_rules_ok_go'):
   assert fn(fname).count('Ld64 ')==body.count('context [ld64 '),(fname,thm,fn(fname).count('Ld64 '),body.count('context [ld64 '))
 seen[unit]=s
 print(unit,len(lemmas),'statements',hashlib.sha256(s.encode()).hexdigest()[:12])
for u,s in seen.items():
 for name,ws in re.findall(r'\((?:AguaLPendingBlock\w+\.)?(\w+) ((?:_ )+)[A-Z]',s):
  if name in arities:assert len(ws.split()) in arities[name],(name,ws.count('_'),arities[name])
prep=seen['AguaLPendingBlockPrepare']
def definition(source,name):
 return re.search(r'Definition '+name+r' :=\s*(.*?)\.\s*\n',source,re.S)[1]
pop=seen['AguaLPendingBlockTemps']
undo=definition(pop,'undo')
assert clean('('+definition(pop,'popBody').replace('undo','('+undo+')')+')')==clean(fn('gen_rec_check_pop_all')[:-1])
middle=definition(prep,'middleCode')[1:-1].strip().split(';\n  ')
tail='('+definition(prep,'finishCode')+')'
for command in middle[::-1]:tail='(Seq '+command+' '+tail+')'
assert clean(definition(prep,'prepBody').replace('(append_code middleCode finishCode)',tail))==clean(fn('gen_rec_check_prep')[:-1])
print('AST structure and names checked. No proof checking attempted.')
