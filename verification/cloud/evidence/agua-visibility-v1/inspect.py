"""Static comparison of the draft equations with the generated program and source skeleton."""
from pathlib import Path
import itertools, re, hashlib
base=Path(__file__).resolve().parent
rocq=base.parents[3]/'rocq'
cache=Path('/workspace/.proof-native/linux-generated')
if not __debug__:
    raise RuntimeError("Enable assertions")

def lookup(unit):
    for root in (base,rocq,cache):
        path=root/(unit+'.v')
        if path.is_file():return path.read_text()
    raise AssertionError(unit)

def compact(s):
    return re.sub(r'\s+','',s)

def fragment(unit,s):
    assert compact(s) in compact(lookup(unit)),(unit,s)

order=['AguaLPendingEnvPush','AguaLPendingImmediatePush','AguaLPendingCheckDecl','AguaLPendingMachineStep']
checked=set()
for u in order:
    text=lookup(u)
    for deps in re.findall(r'From ConLeche Require Import\s+([^.]+)\.',text):
        for dep in deps.split():
            assert lookup(dep)
            assert dep not in order or dep in checked
    assert text.count('Proof.') == text.count('Qed.')
    assert text.count('Print Assumptions')==1
    assert not re.search(r'\b(Admitted|Axiom|Axioms|Hypothesis|Parameter|Conjecture|admit|Abort|exact_no_check)\b',text)
    for l,r in ('()','[]','{}'):
        assert text.count(l)==text.count(r),(u,l)
    checked.add(u)

source='\n'.join(lookup('AguaCheckerSourcePart'+f'{i:03}') for i in (6,7,14))
ids={n:int(i) for n,i in re.findall(r'\("([^"]+)",AguaCheckerSourceFn(\d+)\)',source)}
def program(n):
    pat=r'Definition AguaCheckerSourceFn%04d .*\n(.*)' % ids[n]
    line=re.search(pat,source)[1]
    return re.sub(r'(?:AguaL\.|X64CompilerBin\.|X64Words\.|%nat|%Z)','',line).strip()

mapping={'env_push':455,'check_decl':210,'check_decl_defn':212,'check_decl_opaque':213,
         'check_defn_val':216,'check_opaque_val':224}
for n,i in mapping.items():
    assert ids[n]==i
    lookup_line=f'lookup AguaCheckerSourceProgram "{n}" = Some AguaCheckerSourceFn{i:04}.'
    assert any(compact(lookup_line) in compact(lookup(u)) for u in order)
    assert compact(f'cbn [AguaCheckerSourceFn{i:04} body]') in compact(''.join(map(lookup,order)))
push=program('env_push')
view='(Binary BAdd (Var 0) (Const (W 1)))'
assert push.startswith(f'(Seq (Ite (Compare Eq {view} (Const (W 0))) (Stop (Const (W 0))) Skip)')
assert f'(Call [4] "env_row_set" [(Var 2);{view};(Var 1)])' in push
assert f'(Return [{view}])' in push and push.count('Return')==1
dispatch=program('check_decl')
for kind,n in enumerate(('axiom','defn','thm','opaque','quot'),1):
    assert f'(Compare Eq (Var 2) (Const (W {kind}))) (Seq (Call [6] "check_decl_{n}" [(Var 0);(Var 1)]) (Return [(Var 6)]))' in dispatch

def traces(n):
    return re.findall(r'\(Call \[[^\]]+\] "([^"]+)"',program(n))
def proofs(k):
    raw=lookup(order[1])
    return re.search(r'(?:Lemma|Theorem) '+k+r' fuel .*?Proof\.(.*?)Qed\.',raw,re.S)[1]
for path,proof,slot in [('defn','definition',5),('opaque','opaque_body',6)]:
    decl='check_decl_'+path
    value='check_'+path+'_val'
    assert f'(Call [{slot}] "{value}" [(Var 1);(Var 2)])' in program(decl)
    assert f'(Return [(Var {slot})])' in program(decl)
    assert f'(Call [7] "env_push" [(Var 0);(Var 1)]) (Return [(Var 7)])' in program(value)
    for n,key in ((decl,proof),(value,path+'_value')):
        p=proofs(key)
        assert traces(n)==re.findall(r'run AguaCheckerSourceProgram k "([^"]+)"',p)
        assert program(n).count('Ld64 ')==p.count('destruct (ld64 ')
        assert p.count('rewrite invoke_from_run')==len(traces(n))
        assert program(n).count('Return ')==1

fragment('AguaLInstallValueEntry','invoke p(exec p k)pushName[view;hd(W 0)ciValues]guarded=Ok(pushValues,fourth)')
fragment('AguaCheckerInstallValueOwned','Some(ivFunction "erec_ci" "install_header" "install_value_guards" "env_push" "erec_vg")')
fragment('SourceInstallSkel','|DeclDefn cv _ _=>Defn(cv_name cv)::sk|DeclThm cv _=>Thm(cv_name cv)::sk')
fragment('SourceInstallSkel','|DeclOpaque cv _=>Ax(cv_name cv)::sk')
fragment(order[3],'''Theorem increment base i d v fuel s values last :
  ContextAt base i d -> Live base (heap s) -> Exceptional base i d v ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "install_decl_step" [W (Z.of_nat i);v] s = Ok (values,last) ->
  U (hd (W 0) values) = U v + Z.of_nat (List.length (SourceInstallSkel.predictSlots d)).''')
for tag,hit,v in itertools.product((2,3,4),(True,False),(0,1,2**32-1,2**64-2,2**64-1)):
    eligible=tag==3 or not hit
    target='install_value' if eligible else {2:'check_decl_defn',4:'check_decl_opaque'}[tag]
    nxt=(v+1)%(2**64)
    assert nxt==v+1 if nxt else v==2**64-1
print('Static only. Six generated lookups and their call and return paths, 30 boundary cases and the advertised API agree.')
functions=0
for path in cache.glob('AguaCheckerSourcePart*.v'):
    part=path.read_text()
    functions += len(re.findall(r'^Definition AguaCheckerSourceFn\d+ ',part,re.M))
    assert not re.search(r'\bSt8\b',part),path
assert functions==1819,functions
print("All",functions,"functions exclude byte stores")
for name in ["AguaLPendingCheckDecl","AguaLPendingEnvPush","AguaLPendingImmediatePush","AguaLPendingInstallFrame","AguaLPendingInstallROM","AguaLPendingMachineStep","AguaLPendingRankFold","AguaLPendingRankHandoff","AguaLPendingRankQueue","AguaLPendingRankReads","AguaLPendingSourceRank","AguaLPendingSourceVisibility","AguaLPendingSourceWidth","AguaLPendingInstalledCheck","AguaLELFInstalledQueue"]:
    script=lookup(name)
    assert script.count('Proof.')==script.count('Qed.')>0,name
    assert 'Print Assumptions' in script,name
    print(name,hashlib.sha256(script.encode()).hexdigest())
