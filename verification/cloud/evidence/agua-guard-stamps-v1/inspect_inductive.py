"""Text and literal ROM checks only, independent of the Rocq verifier."""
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
here=Path(__file__).resolve().parent
rocq=here.parents[3]/'rocq'
order=['AguaLPendingBasisPin','AguaLPendingIndSource','AguaLPendingIndCount','AguaLPendingIndBranch','AguaLPendingIndWidth']
def read(unit):
 for d in (here,rocq,cache):
  p=d/(unit+'.v')
  if p.is_file():return p.read_text()
 raise AssertionError(unit)
drafts={}
for unit in order:
 s=read(unit)
 for deps in re.findall(r'From ConLeche Require Import\s+([^.]+)\.',s):
  for dep in deps.split():
   read(dep)
   assert dep not in order or dep in drafts
 for a,b in ('()','{}','[]'):
  assert s.count(a)==s.count(b),(unit,a)
 assert s.count('Proof.')==s.count('Qed.')
 assert s.count('Print Assumptions')==1
 assert not re.search(r'\b(Admitted|admit|Axiom|Axioms|Parameter|Conjecture|Abort|exact_no_check)\b',s)
 names=re.findall(r'(?:Lemma|Theorem) (\w+)',s)
 for name in re.findall(r'\b'+unit+r'\.(\w+)',s.split('Print Assumptions')[1]): assert name in names
 drafts[unit]=s
 print(unit,len(names),'statements',hashlib.sha256(s.encode()).hexdigest()[:12])
s=''.join(drafts.values())
pairs={'basis_pin_hit':52,'check_ind_decl':223,'check_shapeless':229,
       'ind_block_to_erec':729,'check_decl':210}
for name,index in pairs.items():
 assert ids[name]==index
 expected='lookup AguaCheckerSourceProgram "'+name+'" = Some AguaCheckerSourceFn%04d'%index
 assert expected in s+read('AguaLPendingIndBlock')+read('AguaLPendingCheckDecl'),expected
 if name!='basis_pin_hit':assert 'cbn [AguaCheckerSourceFn%04d body]'%index in s
 assert 'AguaCheckerSourcePart'+units[index] in s
basis=drafts['AguaLPendingBasisPin']
def clean(s):
 return re.sub(r'(?<=[\[;])\((Var[0-9]+|Const\(W[0-9]+\))\)(?=[\];])',r'\1',re.sub(r'\s+|AguaL\.|%nat','',s))
def expand(n):
 x=re.search(r'\bDefinition '+n+r' :=\s*(.*?)\.\s*\n',basis,re.S)[1]
 return re.sub(r'\b(unequal|scanBody|scan|miss|compareRows|names|trial|search)\b',lambda m:'('+expand(m[1])+')',x)
assert clean('('+expand('pinBody')+')')==clean(fn('basis_pin_hit')[:-1])
for name,calls in {
 'check_ind_decl':['basis_pin_hit','check_basis_decl','ind_params_ok','block_parts','check_block','check_shapeless'],
 'check_shapeless':['check_shapeless_formers'],
 'ind_block_to_erec':['erec_alloc','ind_copy_go']}.items():
 assert re.findall(r'Call \[[0-9;]+\] "([^"]+)"',fn(name))==calls
assert '(Stop (Const (W 38)))' in fn('check_shapeless')
assert 'U count=Z.of_nat(List.length infos)' in read('AguaLFrontInductiveRowMeaning')
assert 'Theorem raw_count' in read('AguaLPendingBasisCount')
assert 'words m (tier0 68) = words base (tier0 68)' in read('AguaLPendingInstallFrame')
assert 'B.blockSplit block with Some (cvs,(cs,rs))' in read('BlockRecCheck')
assert 'list_Name_eqb (map (fun c => cv_name (fst c)) (B.allCtors p)) (map (fun c => cv_name (fst c)) cs)' in read('BlockRecCheck')
assert 'Theorem pass mode fuel fe p isRec' in read('CachedSkelBlock')
print('Static checks only. No compiler or proof run.')
