"""Static checks of the axiom width draft against the generated checker sources.
No proof execution. This does not claim that any draft proof passed Rocq.
"""
from pathlib import Path
import itertools, re, hashlib

base = Path(__file__).resolve().parent
rocq = base.parents[3] / 'rocq'
cache = Path('/workspace/.proof-native/linux-generated')
if not __debug__: raise RuntimeError('Enable assertions')

def lookup(unit):
    for root in (base, rocq, cache):
        path = root / (unit + '.v')
        if path.exists():
            return path.read_text()
    raise AssertionError(unit)

def fragment(unit, text):
    compact = lambda s: re.sub(r'\s+', '', s)
    assert compact(text) in compact(lookup(unit)), (unit, text)

name, record, standard, width = order = ['AguaLPendingAxiom'+k for k in ('Name', 'Record', 'Standard', 'Width')]
checked = set()
for unit in order:
    src = lookup(unit)
    for deps in re.findall(r'From ConLeche Require Import\s+([^.]+)\.', src):
        for dep in deps.split():
            assert lookup(dep)
            assert dep not in order or dep in checked
    assert src.count('Proof.') == src.count('Qed.')
    assert src.count('Print Assumptions') == 1
    assert 'Module '+unit+'.' in src and 'End '+unit+'.' in src
    assert not re.search(r'\b(Admitted|Axiom|Axioms|Hypothesis|Parameter|Conjecture|admit|Abort|exact_no_check)\b',src)
    for left, right in ('()', '[]', '{}'):
        assert src.count(left) == src.count(right), (unit, left)
    checked.add(unit)

source = '\n'.join(lookup(f'AguaCheckerSourcePart{i:03}') for i in (6,14,40,48))
ids = {n:int(i) for n,i in re.findall(r'\("([^"]+)",AguaCheckerSourceFn(\d+)\)',source)}
def program(n):
    pat = r'Definition AguaCheckerSourceFn%04d .*\n(.*)' % ids[n]
    line = re.search(pat,source)[1]
    return re.sub(r'(?:AguaL\.|X64CompilerBin\.|X64Words\.|%nat|%Z)','',line).strip()

for key, unit, i in (('check_decl', 'AguaLPendingCheckDecl', 210), ('check_decl_axiom', width, 211),
                     ('std_axiom_ok', standard, 1537), ('env_push', 'AguaLPendingEnvPush', 455)):
    assert ids[key] == i
    fragment(unit, f'lookup AguaCheckerSourceProgram "{key}" = Some AguaCheckerSourceFn{i:04}.')
assert ids['pin_at'] == 1293
fragment('AguaLPinAt', program('pin_at').replace('(', '', 1).removesuffix(').').replace('[(Ld64', '[Ld64').replace(')))]', '))]'))
fragment(name,'lookup AguaCheckerSourceProgram "pin_at" = Some AguaLPinAt.exactPinAt.')
assert '(Compare Eq (Var 2) (Const (W 1))) (Seq (Call [6] "check_decl_axiom" [(Var 0);(Var 1)]) (Return [(Var 6)]))' in program('check_decl')
assert '(Ite (Compare Eq (Binary BAdd (Var 0) (Const (W 1))) (Const (W 0))) (Stop (Const (W 0))) Skip)' in program('env_push')

def check_axiom(x):
    def pins(x):
        return [int(i) for i in re.findall(r'"pin_at" \[\(Const \(W (\d+)\)\)\]',x)]
    assert pins(x) == [4,42,45,46,32,33,13]
    std = program('std_axiom_ok')
    assert pins(std) == [32,0,33]
    assert '(Assign 3 (Ld64 136 (Var 1)))' in std
    assert std.count('Compare Eq (Var 3)') == 2
    assert re.findall(r'\(Compare Eq \(Var 3\) \(Var (\d+)\)\)',std) == ['2','7']
    assert std.endswith('(Return [(Const (W 0))])))))).')
    assert re.findall(r'\(Call \[[^\]]+\] "([^"]+)"',x) == [
        'erec_ci','pin_at','rom_basis_decls','ci_canon_eq','check_constant_val',
        'std_axiom_ok','env_push','pin_at','trust_compiler_ok','env_push','pin_at','pin_at',
        'of_reduce_ax_ok','env_push','pin_at','pin_at','pin_at']
    assert '(Assign 3 (Ld64 136 (Binary BAdd (Var 2) (Const (W 1)))))' in x
    assert x.count('(Call [10] "env_push" [(Var 1);(Var 2)]) (Return [(Var 10)])') == 3
    assert re.findall(r'\(Return \[\(Var (\d+)\)\]\)',x) == ['1','10','10','10','1']
    assert x.count('Return') == 5
    draft = lookup(width)
    assert pins(x) == [int(i) for i in re.findall(r'"pin_at" \[W (\d+)\]',draft)]
    assert draft.count('finish_push H signal.') == 4  # copied reduce-branch tactics
    assert re.findall(r'"pin_at" \[W (\d+)\]',lookup(standard)) == ['32','33']

x = program('check_decl_axiom')
check_axiom(x)
for mutation in [x.replace('"pin_at" [(Const (W 42))]', '"pin_at" [(Const (W 13))]'),
                 x.replace('(Return [(Var 1)])','(Return [(Var 10)])',1),
                 x.replace('(Call [10] "env_push" [(Var 1);(Var 2)])','(Call [10] "env_push" [(Var 0);(Var 2)])')]:
    try:
        check_axiom(mutation)
    except AssertionError:
        pass
    else:
        raise AssertionError('Mutation not detected')

raw = re.search(r'Definition checkerReservedPrimaryNames.*',lookup('AguaCheckerReservedNameValues'))[0]
names = ['.'.join(''.join(map(chr,map(int,re.findall(r'(\d+)%nat',chars)))) for chars in re.findall(r'\[([^]]*)\]',item))
         for item in raw.split(':=')[1][1:-2].split(');(')]
pins = {4:'Quot.sound',13:'sorryAx',32:'propext',33:'Classical.choice',42:'Lean.trustCompiler',
        45:'Lean.ofReduceNat',46:'Lean.ofReduceBool'}
for index, label in pins.items():
    assert names[index] == label, (index,names[index],label)
for j, n in [(4,'quotSoundName'),(13,'sorryAxName')]:
    fragment(name,f'nth_error checkerReservedPrimaryNames {j} = Some {n}')
fragment(name, 'In j [32%nat;33%nat;42%nat;45%nat;46%nat]')
fragment('AguaLPendingDeclSafe', 'arrayProgramSafeb 136 stable AguaCheckerSourceProgram = true')
assert '"check_constant_val"' not in lookup('AguaLPendingDeclSafe').split('Definition stable name')[1].split('Lemma pool_safe')[0]
fragment('SourceInstallSkel', '|DeclAxiom cv=>if Name_eqb(cv_name cv)sorryAxName||Name_eqb(cv_name cv)quotSoundName then sk else Ax(cv_name cv)::sk')
fragment('AguaLPendingMachineStep', 'forall k start results done, Live base (heap start) -> invoke AguaCheckerSourceProgram')
fragment(width, '''Theorem axiom base i cv v :
  ContextAt base i (DeclAxiom cv) ->
  AguaLPendingMachineStep.Exceptional base i (DeclAxiom cv) v.''')
fragment(name,'Theorem no_basis base i kind : ContextAt base i (DeclBasis kind) -> False.')
layout = lookup('AguaLErecCiWrites').split('Definition ciMemory')[1].split('Local Opaque')[0]
assert layout.count('set64') == 8
assert re.findall(r'add pointer\(W (\d+)\)',layout) == list('1234567')
assert '(tier0 136)(add pointer(W 1))(mask32(declWord m index 2))' in layout
fragment(record, 'do 6 (rewrite read_word_set64_index in Read')
modulus = 2**64
for ptr in (0,1,2**32-1,*range(modulus-9,modulus)):
    assert (ptr+1)%modulus not in {(ptr+n)%modulus for n in range(2,8)}

def path(label, view, canonical, standard, trust, reduce):
    if label == pins[4]:
        return view if canonical else None
    if label in (pins[32],pins[33]) and standard:
        pass
    elif label == pins[42] and trust:
        pass
    elif label in (pins[45],pins[46]) and reduce:
        pass
    elif label == pins[13]:
        return view
    else:
        return None
    return (view+1)%modulus or None

successes = 0
views = [0,1,2**32-1,modulus-2,modulus-1]
for label, view, gates in itertools.product([*pins.values(),'example'], views, itertools.product([False,True], repeat=4)):
    out = path(label,view,*gates)
    if out is not None:
        assert out == view + (label not in ('sorryAx','Quot.sound'))
        successes += 1

print('Static only. 5 generated lookups, 7 pins, 3 negative mutations, 12 wraparound offsets,',
      f'{successes} successful cases out of 640 gate and view cases, API and source slot checks agree.')
for unit in order:
    print(unit,hashlib.sha256(lookup(unit).encode()).hexdigest())
