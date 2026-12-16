"""Static syntactic checks for all generated checker calls and LQ writers."""
import hashlib
import re
import sys
from pathlib import Path
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base.parent/'agua-worker-widths-v1'))
from check_lq_sites import program,parse,closure
fs=program(Path('/workspace/.proof-native/linux-generated'))
def stmts(c):
 if c[0] in ('Seq','Ite'):
  yield from stmts(c[-2]);yield from stmts(c[-1])
 elif c[0]=='While':yield from stmts(c[-1])
 else: yield c
def relevant(c):
 if c[0] in ('St64','St32T','St64T','Copy64','Copy8W'):
  arr=c[1] if not isinstance(c[1],list) else c[1][1]
  if arr=='105':return True
  if arr=='1':
   return c[0]!='St64' or c[2][0]!='Const' or c[2][1][1]=='116'
 return False
sites={f:[s for s in stmts(parse(src)) if relevant(s)] for f,src in fs.items()}
sites={f:s for f,s in sites.items() if s}
src=base.parents[3]
rocq=src/'rocq'
gen=Path('/workspace/.proof-native/linux-generated')
base=rocq
if not __debug__: raise RuntimeError('Enable assertions')
sys.path.insert(0,str(src/'verification'/'cloud'))
import rocq_dependencies as dep
order=['AguaLPendingStamp'+suffix for suffix in ('Memory','Put','Calls')]
for pos,name in enumerate(order):
    path=base/(name+'.v')
    text=dep.uncomment(path.read_text())
    assert text.count('Proof.')==text.count('Qed.') and text.count('Print Assumptions')==1
    assert not re.search(r'\b(?:admit|Admitted|Abort|Axiom|Axioms|Hypothesis|Hypotheses|Parameter|Parameters|Conjecture|Unshelve|exact_no_check)\b',text)
    assert 'Module '+name+'.' in text and 'End '+name+'.' in text
    stack=[]
    for c in text:
        if c in '([{':stack.append(c)
        if c in ')]}':assert stack.pop() == '([{'[')]}'.index(c)]
    assert not stack
    imports=dep.imports(path)
    for unit in imports:
        assert any((root/(unit+'.v')).is_file() for root in (base,rocq,gen)),unit
        assert unit not in order or unit in order[:pos]
    for module,ref in set(re.findall(r'\b(Agua\w+|X64Words)\.(\w+)',text)):
        if module==name:continue
        assert module in imports,(module,path)
        source=next(root/(module+'.v')for root in (base,rocq,gen) if(root/(module+'.v')).exists())
        assert re.search(r'\b'+ref+r'\b',source.read_text()),(module,ref)
    print(name,text.count('Qed.'),'proof scripts',hashlib.sha256(path.read_bytes()).hexdigest())
assert len(fs)==1819
assert len(set(fs))==len(fs)
blocked={'check','check_b'}
def footprint(statement):
    if statement=='Skip' or statement=='Break':return True
    tag=statement[0]
    if tag=='Call':return statement[2] in fs and statement[2] not in blocked
    if tag in ('Return','Assign','St8','Stop','GSet','Scan8'):return True
    assert tag in ('St64','St64T','St32T','Copy64','Copy8W'),statement
    addr=statement[1]
    array=addr[1] if isinstance(addr,list) else addr
    if array=='105':return False
    if array!='1':return True
    if tag!='St64':return False
    i=statement[2]
    if i[0]=='Const':return int(i[1][1])!=116
    if i[:2]!=['Binary','BAdd'] or i[2][0]!='Const':return False
    start=int(i[2][1][1]);off=i[3]
    return (off[:2]==['Binary','BAnd'] and off[3]==['Const',['W','1']]
            and start+1<2**64 and not(start<=116<=start+1))
def badsites(program):
    return {n:bad for n,s in program.items() if (bad:=[c for c in stmts(parse(s)) if not footprint(c)])}
unsafe=badsites(fs)
assert {n:len(cs)for n,cs in unsafe.items()}=={'check':1,'check_b':1,'lq_clear':1,'lq_put':11}
assert len(set(sites)-set(unsafe))==20
for name,size in [('check_a',1813),('install_decl_step',1418),('check_pending',580),('infer',533)]:
    used=closure(fs,name)
    assert len(used)==size
    assert not used.intersection(blocked)
    print(name,size,sorted(used.intersection(unsafe)))
assert [name for name,f in fs.items() if '"lq_put"' in f]==['lvl_eq_rec']
assert [name for name,f in fs.items() if '"lq_clear"' in f]==['flush_caches']
assert not footprint(['Call',['0'],'check_b',[]])
assert not footprint(['Copy8W',['Plain','105']])
assert not footprint(['St64','1',['Binary','BAdd',['Const',['W','115']],['Binary','BAnd',['Var','0'],['Const',['W','1']]]]])
assert not footprint(['St32T','1'])
assert not footprint(['St64','1',['Const',['W','116']]])
assert not footprint(['St64','105',['Var','2']])
assert [s[-1]for s in unsafe['lq_put']]==[['Var',i]for i in ['6','10','11','12','6','7','8','6','0','1','2']]
for slot in [0,1,2,2**32-1,2**62-1,2**62,2**63,2**64-2,2**64-1]:
    for offset in range(4):
        assert ((4*slot+offset)%2**64)%4==offset
for old in [0,1,2,2**32-1,2**63,2**64-3,2**64-2,2**64-1]:
    earlier=(old+1)%2**64
    later=(old+2)%2**64
    if later:
        assert later==earlier+1
    else:
        assert old==2**64-2
api=(base/'AguaLPendingStampCalls.v').read_text()
assert 'Definition allowed name := negb (String.eqb name "check" || String.eqb name "check_b").' in api
assert 'Theorem invoke_safe name k args s ws t :' in api
assert '  allowed name = true ->' in api
assert '  Bounded (heap s) -> Bounded (heap t).' in api
print('Static only. Full checker footprint agrees, including 20 masked control writes, two writer helpers, six negative test cases and wrapping arithmetic.')
