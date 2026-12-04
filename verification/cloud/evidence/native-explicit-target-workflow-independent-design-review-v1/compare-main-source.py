"""Pure retained-source comparison supplement; does not elaborate a Lean theorem."""
from pathlib import Path
import hashlib
import json

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
OUT = Path(__file__).parent
pins = json.loads((OUT/'checks.json').read_text())['checked_inputs']

def read(path):
    assert path.is_relative_to(C) and path.resolve() == path
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == pins[str(path)]['sha256']
    return raw

ledger = json.loads(read(C/'evidence/native-explicit-target-workflow-design-v1/source-scope-ledger.json'))
main = {key:{r['module']:r for r in workspace['rows'] if r['in_MainTheorem_closure']}
        for key,workspace in ledger['workspaces'].items()}
a,b = main['conleche'],main['conagua']
changed = [dict(module=n,standalone_sha256=a[n]['sha256'],vendored_sha256=b[n]['sha256'])
           for n in sorted(a.keys() & b.keys()) if a[n]['sha256'] != b[n]['sha256']]
saved = json.loads(read(C/'evidence/native-challenge-scope-source-v1/cross-workspace-comparison.json'))
assert changed == saved['shared_main_modules_with_changed_source']
assert sorted(b.keys()-a.keys()) == saved['additional_vendored_main_modules'] == ['ConLeche.Util.PtrEq']
assert sorted(a.keys()-b.keys()) == saved['additional_standalone_main_modules'] == []
base = C/'evidence/native-explicit-header-census-v1'
rawa = read(base/a['ConLeche.MainTheorem']['snapshot_relative'])
rawb = read(base/b['ConLeche.MainTheorem']['snapshot_relative'])
assert rawa == rawb
text = rawb.decode()
expected = [
'''theorem model_exists (V : Type w) [SetTheory V]
    (pins : List NatOpPinSet) (ds : Array Declaration) (env : Env)
    (accepted : checkDecls .verified pins ds = .ok env) :
    Nonempty (Model V env) := by''',
'''theorem no_False_declaration (V : Type w) [SetTheory V]
    (pins : List NatOpPinSet) (chunks : List ByteArray)
    (h : jsonWithTheoremFalse chunks) :
    ∃ e, (do
      let pre ← builtinPreludeE
      let r ← parseChunks chunks
      let ds := preparePrelude pre r.decls
      checkDecls .verified pins ds) = .error e := by''']
assert text.count('universe w') == 1
statements = []
for statement in expected:
    assert text.count(statement) == 1
    statements.append(dict(text=statement,start_line=text[:text.index(statement)].count('\n')+1,
                           sha256=hashlib.sha256(statement.encode()).hexdigest()))
axioms = read(base/'sources/conleche/tests/ConLecheTests/Axioms.lean').decode()
for name in ['ConLeche.model_exists','ConLeche.no_False_declaration']:
    assert "info: '"+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]\n-/\n#guard_msgs in\n#print axioms "+name in axioms
result = dict(schema='native_explicit_main_source_comparison_v1',shared_main_sources=len(a.keys() & b.keys()),
    changed_sources=changed,additional_vendored_sources=sorted(b.keys()-a.keys()),
    equal_MainTheorem_source_sha256=hashlib.sha256(rawa).hexdigest(),exact_source_statements=statements,
    standalone_axiom_guard_source_matches_expected_list=True,
    nightly_axiom_or_type_observation=False,compiled_trust_audit=False,
    proof_acceptance=False,full_port_complete=False)
with (OUT/'main-source-checks.json').open('x') as stream:
    stream.write(json.dumps(result,indent=2,sort_keys=True)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in ['exact_source_statements','changed_sources']},indent=2))
