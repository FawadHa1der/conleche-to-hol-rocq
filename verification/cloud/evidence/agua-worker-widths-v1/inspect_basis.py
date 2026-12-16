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
order=['AguaLPendingBasisCount','AguaLPendingBasisWidth','AguaLPendingQuotWidth']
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
pairs={'rom_u64':1464,'rci_slot':1386,'rci_block':1375,'rom_basis_decls':1439,'rom_basis_decls_a':1440,
       'install_basis_decl':797,'install_basis_decls':798,'check_basis_decl':179,
       'check_decl_quot':214,'check_decl':210}
for name,index in pairs.items():
 assert ids[name]==index
 expected='lookup AguaCheckerSourceProgram "'+name+'" = Some AguaCheckerSourceFn%04d.'%index
 assert expected in (s if name!='check_decl' else read('AguaLPendingCheckDecl')),expected
 assert 'cbn [AguaCheckerSourceFn%04d body]'%index in s
 assert 'AguaCheckerSourcePart'+units[index] in s
assert '(Ld8x8 (ArrBytes 244) (Var 0))' in fn('rom_u64')
assert '(Binary BAdd (Const (W 1600)) (Binary BMul (Const (W 8)) (Var 0)))' in fn('rci_slot')
assert '(Return [(Var 3);(Var 2)])' in fn('rci_block')
assert '(Call [1;2] "rci_block" [(Binary BAdd (Var 0) (Const (W 5)))])' in fn('rom_basis_decls_a')
assert '(Call [5] "env_push" [(Var 0);(Var 1)])' in fn('install_basis_decl')
assert '(Call [4] "install_basis_decls" [(Var 4);(Binary BAdd (Var 1) (Const (W 1)));(Binary BSub (Var 2) (Const (W 1)))])' in fn('install_basis_decls')
assert '(Call [7] "install_basis_decls" [(Var 0);(Var 5);(Var 6)])' in fn('check_basis_decl')
assert '(Ld64 67 (Binary BAdd (Const (W 7)) (Binary BMul (Const (W 8)) (Var 0))))' in fn('check_decl_quot')
assert '(Call [6] "check_basis_decl" [(Var 1);(Const (W 4))])' in fn('check_decl_quot')
assert '(Call [6] "check_decl_quot" [(Var 0);(Var 1)])' in fn('check_decl')
assert 'Definition checkerPinROM := AguaCheckerSourceData0006.' in read('AguaCheckerPinStage')
line=next(l for l in read('AguaCheckerSourceData').splitlines() if 'Definition AguaCheckerSourceData0006 ' in l)
rom=bytes(map(int,re.findall(r'B ([0-9]+)%Z',line)))
assert len(rom)==21375
u=lambda i:int.from_bytes(rom[i:i+8],'little')
for i,(name,w) in enumerate(zip(('Eq','Nat','Empty','False','Quot'),(3,4,2,2,5))):
 a=1600+i*8
 assert u(1600+u(a))==w
 assert f"Basis{name} => {u(a)}" in s
 a=1600+(i+5)*8
 off=u(a)
 assert u(1600+off)==w
 assert f'Basis{name} => {off}' in s
 assert f'Basis{name} => {w}' in read('AguaLPendingSourceWidth')
 print(name,'table',a,'offset',off,'count',u(1600+off))
for q,i in zip(('QType','QCtor','QLift','QInd'),range(1,5)):
 assert f'{q}=>code=W {i}' in read('AguaLFrontDeclAcceptedMetadata')
 assert f'[W {i-1};add (hd (W 0) records) (W 1)]' in s
assert 'QSound=>False' in read('AguaLFrontDeclAcceptedMetadata')
print('Static checks only. No compiler or proof run.')
