"""Pinned source/metadata alias witness; no binary, alias or prepare access."""
import ast,hashlib,json
import select_metadata as S
source_path=S.E+'/persistent-string-promotion-boundary-builder-source-v2/materialize_boundary.py'
source=S.read(source_path,'c0a124febe5343c087ab963fe3804a7c720226b9bbc939aad1f52aa576892d9b')
B={'__name__':'_alias_source_witness'};exec(compile(source,source_path,'exec'),B)
base_path=S.C+'/persistent-string-promotion-launcher-candidate-v6.json';base=S.doc(base_path)
native=base['predecessors']['native'];receipt_path=native['receipt_path'];receipt=S.doc(receipt_path)
alias='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3';canonical=B['PYTHON'];sha=B['PYTHON_SHA']
assert set(native['command_inputs_sha256'])-set(receipt['inputs'])=={alias}
assert set(receipt['inputs'])-set(native['command_inputs_sha256'])=={canonical}
assert native['command_inputs_sha256'][alias]==receipt['inputs'][canonical]==sha
assert {canonical if p==alias else p:h for p,h in native['command_inputs_sha256'].items()}==receipt['inputs']
errors={}
try:B['descriptor']({'path':alias,'sha256':sha})
except ValueError as e:errors['Memory_descriptor_alias']=str(e)
else:raise AssertionError('V2 unexpectedly accepts alias')
assert B['descriptor']({'path':canonical,'sha256':sha})=={'path':canonical,'sha256':sha}
hp,hh=B['SOURCES']['helper'];H={'__name__':'_alias_helper_witness'};exec(compile(S.read(hp,hh),hp,'exec'),H)
try:H['Inputs'](None,None,{alias:sha},B['strict_json'])
except ValueError as e:errors['unchanged_V8_input_map_alias']=str(e)
else:raise AssertionError('V8 unexpectedly accepts alias')
H['Inputs'](None,None,{canonical:sha},B['strict_json'])
lp,lh=B['SOURCES']['legacy'];legacy=S.read(lp,lh).decode();tree=ast.parse(legacy)
node=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='legacy_predecessors')
calls=[n for n in ast.walk(node)if isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute)and isinstance(n.func.value,ast.Name)and n.func.value.id=='snapshot'and n.func.attr=='bind']
assert len(calls)==1 and calls[0].lineno==339
report={'schema':'persistent_string_promotion_v2_exact_native_alias_counterexample_v1',
 'materializer':{'path':source_path,'sha256':hashlib.sha256(source).hexdigest()},
 'native_plan':{'path':base_path,'sha256':S.state['pins'][base_path]['sha256']},
 'native_actual_receipt':{'path':receipt_path,'sha256':S.state['pins'][receipt_path]['sha256']},
 'legacy':{'path':lp,'sha256':lh},'recovery':{'path':hp,'sha256':hh},
 'alias':{'path':alias,'sha256':sha},'canonical':{'path':canonical,'sha256':sha},
 'exact_native_input_difference_is_only_alias':True,'normalization_matches_actual_receipt_map':True,
 'legacy_callsite_lines':[338,339],'legacy_callsite':legacy.splitlines()[337:339],
 'source_predicate_errors':errors,'canonical_descriptor_and_unread_Inputs_constructor_accepted':True,
 'required_resolution':'Keep Memory/Inputs canonical. A reviewed snapshot-view successor may map only the fixed alias to canonical authenticated bytes; physical alias identity remains separate root/guard work.',
 'other_explicit_bind_calls_in_legacy_predecessors':0,'Python_binary_or_alias_opened':False,
 'physical_alias_identity_checked':False,'actual_prepare_or_guard_executed':False,'frozen_V2_modified':False,
 'proof_acceptance':False,'full_port_complete':False}
p=S.OUT/'alias-counterexample-v1.json'
with p.open('xb')as f:f.write(S.encode(report))
S.save();print(json.dumps({'counterexample':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),
 'errors':errors,'actual_prepare_or_guard_executed':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
