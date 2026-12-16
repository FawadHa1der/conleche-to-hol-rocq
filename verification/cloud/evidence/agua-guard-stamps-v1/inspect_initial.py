"""Check the draft's inputs, source call order and lexical structure only."""
from pathlib import Path
from hashlib import sha256
import sys, re
here = Path(__file__).resolve().parent
repo = here.parents[3]
here=repo/'rocq'
if not __debug__: raise RuntimeError('Enable assertions')
gen = Path('/workspace/.proof-native/linux-generated')
sys.path.insert(0, str(repo / 'verification/cloud'))
import rocq_dependencies as dep
path = here / 'AguaLPendingStampInitial.v'
src = path.read_text()
s = dep.uncomment(src)
assert s.count('Proof.') == s.count('Qed.') == 10
assert src.count('Print Assumptions') == 1
assert not re.search(r'\b(?:admit|Admitted|Abort|Axiom|Axioms|Hypothesis|Hypotheses|Parameter|Parameters|Conjecture|Unshelve)\b|Module\s+\w+\s*:=',s)
assert all(line.rstrip()==line for line in src.splitlines())
stack = []
for ch in s:
    if ch in '([{': stack.append(ch)
    if ch in ')]}': assert stack.pop() == '([{'[')]}'.index(ch)]
assert not stack
roots = (repo/'rocq',gen)
refs = {}
for name in dep.imports(path):
    ref = next((root/(name+'.v') for root in roots if (root/(name+'.v')).is_file()),None)
    assert ref, name
    refs[name] = dep.uncomment(ref.read_text())
for module, name in set(re.findall(r'\b(Agua\w+|X64Words)\.(\w+)',s)):
    definition = refs[module] if module != path.stem else s
    assert re.search(r'\b(?:Lemma|Theorem|Corollary|Definition)\s+'+name+r'\b',definition),(module,name)
for key in sorted(set(re.findall(r'\bchecker\w+',s))):
    defining=[m for m,text in refs.items() if re.search(r'(?:Lemma|Theorem|Definition|Corollary)\s+'+key+r'\b',text)]
    assert len(defining)==1,(key,defining)
print(f'{len(refs)} direct imports and qualified references checked')
helper = (here/"AguaLPendingStampCalls.v").read_text()
assert 'Definition allowed name := negb (String.eqb name "check" || String.eqb name "check_b").' in helper
assert 'Theorem invoke_safe name k args s ws t' in helper
assert 'Bounded (heap s) -> Bounded (heap t).' in helper
used = re.findall(r'AguaLPendingStampCalls.invoke_safe "(\w+)"',src)
assert not {'check','check_b'}.intersection(used)
mapping, bodies = {}, {}
for chunk in sorted(gen.glob('AguaCheckerSourcePart*.v')):
    content = chunk.read_text()
    mapping.update(re.findall(r'\("(\w+)",AguaCheckerSourceFn(\d+)\)',content))
    bodies.update(re.findall(r'Definition AguaCheckerSourceFn(\d+) :(.*?)\.\n',content,re.S))
assert set(used) <= set(mapping),set(used)-set(mapping)
for fn,expected in {
    'install_decl_step':['and_pin_ok','install_step'],
    'install_step':['tbl_cnt','flush_caches','scratch_enter','install_step_go','is_none','is_some'],
    'is_none':['tbl_grown','promote_new','scratch_drop'],
    'is_some':['tbl_grown','promote_vg','pend_push','promote_new','scratch_drop'],
}.items():
    got = re.findall(r'AguaL\.Call \[[^\]]*\] "(\w+)"',bodies[mapping[fn]])
    assert got==expected,(fn,got)
print(f'{len(used)} invoke_safe applications, including {len(set(used))} allowed checker functions. Installation call sequences matched.')
print(path.name,len(src.splitlines()),s.count('Qed.'),sha256(src.encode()).hexdigest())
