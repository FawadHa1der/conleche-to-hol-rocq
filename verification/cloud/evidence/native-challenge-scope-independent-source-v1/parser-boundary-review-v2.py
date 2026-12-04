"""Pure parser boundary checks on retained bytes and artificial headers only."""
import ast
import dataclasses
import hashlib
import json
from pathlib import Path
import re
import sys
import types

C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
E=C/'evidence/native-challenge-scope-independent-source-v1'
P=C/'native_helper_artifact_contract_v2.py'
text=P.read_text();nodes=ast.parse(text).body
selected=[n for n in nodes if (isinstance(n,ast.FunctionDef) and n.name in ('require','dotted','header')) or (isinstance(n,ast.ClassDef) and n.name=='ContractError')]
ns={'re':re,'IDENT':re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")}
exec(compile(ast.Module(body=selected,type_ignores=[]),str(P),'exec'),ns)
Q=C/'native_helper_semantics_core_v2.py';qtext=Q.read_text()
# The source is explicitly pure; only the selected parser/value declarations
# are executed. No runtime observation, provider or filesystem helper exists.
qnodes=[n for n in ast.parse(qtext).body if (isinstance(n,ast.FunctionDef) and n.name in ('require','parse_header','module_name')) or (isinstance(n,ast.ClassDef) and n.name in ('SemanticError','Import','Header'))]
module=types.ModuleType('independent_native_header_boundary');sys.modules[module.__name__]=module
module.__dict__.update(dataclass=dataclasses.dataclass,re=re,IDENT=ns['IDENT'])
exec(compile(ast.Module(body=qnodes,type_ignores=[]),str(Q),'exec'),module.__dict__)
snapshots=[]
for p in (C/'evidence/native-challenge-scope-source-v1/sources').rglob('*.lean'):
    raw=p.read_bytes();a=ns['header'](raw);b=module.parse_header(raw)
    strong={tuple(row.name) for row in b.imports}
    assert set(a['imports'])==strong and a['module']==b.is_module
    snapshots.append({'path':str(p),'sha256':hashlib.sha256(raw).hexdigest(),'module':a['module'],'import_names':sorted('.'.join(n) for n in strong)})
valid=[b'module\n/- outer /- nested -/ -/\npublic import A\nmeta import B\n', b'prelude\nimport A\n', b'-- lead\nimport A\nimport B\n']
for raw in valid:
    a=ns['header'](raw);b=module.parse_header(raw);assert set(a['imports'])=={tuple(r.name)for r in b.imports}
refused=[]
for raw in [b'\xef\xbb\xbfimport A\n',b'/- missing',b'import \xc2\xabA\xc2\xbb\n',b'module\npublic import all A\n',b'public import A\n']:
    try:ns['header'](raw)
    except ValueError:refused.append(raw.hex())
    else:raise RuntimeError('unsupported selected header accepted')
limits=[]
for raw in [b'importFoo\nimport ConLeche.Challenge\n',b'moduleSuffix\nimport ConLeche.Challenge\n']:
    ordinary=ns['header'](raw)
    assert ('ConLeche','Challenge')not in ordinary['imports']
    try:module.parse_header(raw)
    except ValueError:limits.append({'artificial_source_hex':raw.hex(),'catalog_stops_before_body':True,'stricter_selected_parser_refuses_ambiguous_prefix':True})
    else:raise RuntimeError('expected explicit coverage boundary')
report={'schema':'native_challenge_header_boundary_review_v1','catalog_sha256':hashlib.sha256(P.read_bytes()).hexdigest(),'stronger_parser_source_sha256':hashlib.sha256(Q.read_bytes()).hexdigest(),
        'retained_snapshots':snapshots,'positive_synthetic_headers':3,'unsupported_header_cases_refused':len(refused),'artificial_coverage_boundary_cases':limits,
        'actual_pinned_source_with_ambiguous_prefix_found':False,'all3207_headers_independently_reparsed':False,
        'interpretation':'The catalog is a source model of an admitted grammar. Its body stopping rule is not a complete source grammar validator; next closure evidence must authenticate supported header coverage and actual selected Lean/Lake resolution.',
        'actual_Lean_or_Lake_execution':False,'proof_acceptance':False,'full_port_complete':False}
with(E/'parser-boundary-review.json').open('x')as f:json.dump(report,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'snapshots':len(snapshots),'valid':3,'refused':len(refused),'scope_boundaries':len(limits)}))
