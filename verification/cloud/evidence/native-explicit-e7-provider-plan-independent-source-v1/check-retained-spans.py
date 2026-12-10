"""Verify only the finite portable source-owner spans; never follow provider paths."""
from pathlib import Path
import ast,hashlib,json
ROOT=Path('/workspace/conleche-to-hol-rocq');E=ROOT/'verification/cloud/evidence';HERE=E/'native-explicit-e7-provider-plan-independent-source-v1'
index=E/'native-explicit-e7-provider-plan-portable-v1/files.json';raw=index.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='f6454f31811f8fa5068aadf320001f8c4c6a1389c5da15a0f86a33e99a8a2f74'
pins={r['path']:r for r in json.loads(raw)['files']}
def read(path):
 relative=str(path.relative_to(ROOT));assert relative in pins
 raw=path.read_bytes();assert len(raw)==pins[relative]['bytes']and hashlib.sha256(raw).hexdigest()==pins[relative]['sha256'];return raw
anchors_path=E/'native-explicit-e7-provider-correspondence-proposal-v1/source-anchors.json'
anchors=json.loads(read(anchors_path))['anchors'];checked=[]
for a in anchors:
 raw=read(ROOT/a['path']);assert hashlib.sha256(raw).hexdigest()==a['source_sha256']
 assert type(a['first_line'])is int and type(a['last_line'])is int and 0<a['first_line']<=a['last_line']
 span=b''.join(raw.splitlines(keepends=True)[a['first_line']-1:a['last_line']]);assert hashlib.sha256(span).hexdigest()==a['span_sha256']
 checked.append({**a,'whole_owner_and_span_verified':True})
assert len(checked)==17
validator=E/'native-explicit-e7-provider-plan-source-v1/provider_plan.py';source=read(validator);tree=ast.parse(source)
functions=[{'name':n.name,'first_line':n.lineno,'last_line':n.end_lineno,'ast_sha256':hashlib.sha256(ast.dump(n,include_attributes=False).encode()).hexdigest()}
           for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))]
result={'schema':'e7_independent_retained_source_spans_v1','verified_owner_spans':checked,'owner_span_count':17,
        'validator':{'path':str(validator.relative_to(ROOT)),'sha256':hashlib.sha256(source).hexdigest(),'definition_anchors':functions},
        'actual_provider_or_original_paths_followed':False,'proof_acceptance':False,'full_port_complete':False}
with(HERE/'retained-source-spans-v1.json').open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'retained_spans':17,'validator_definition_anchors':len(functions),'actual_provider_access':False}))
