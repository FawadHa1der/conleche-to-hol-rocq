"""Preserve V2's exact V6 alias callsite refusal with true-hash fictional buffers only."""
import ast,hashlib,json,math,re
from pathlib import Path,PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
P=E/'persistent-string-promotion-boundary-builder-source-v3'
W=E/'persistent-string-promotion-boundary-selection-v2/attempt01/alias-counterexample-v1.json'
WSHA='dd900fec90d2fd087b419255c502ea0d2e8b75f2ff7abb42f8d39f4e6a772f0d'
def sha(b):return hashlib.sha256(b).hexdigest()
def checked(p,d):
 b=Path(p).read_bytes();assert len(b)<2**21 and sha(b)==d,str(p);return b
witness=json.loads(checked(W,WSHA));blobs={str(W):checked(W,WSHA)}
for key in ('materializer','legacy','native_plan','native_actual_receipt','recovery'):
 value=witness[key];blobs[value['path']]=checked(value['path'],value['sha256'])
plan=json.loads(blobs[witness['native_plan']['path']]);receipt=json.loads(blobs[witness['native_actual_receipt']['path']])
actual_native=plan['predecessors']['native']['command_inputs_sha256'];alias=witness['alias']['path'];canonical=witness['canonical']['path'];real_sha=witness['alias']['sha256']
assert len(actual_native)==7 and actual_native[alias]==real_sha and alias not in receipt['inputs'] and receipt['inputs'][canonical]==real_sha
assert {canonical if p==alias else p:h for p,h in actual_native.items()}==receipt['inputs']
source=blobs[witness['materializer']['path']];tree=ast.parse(source)
names={'Memory','RetainedSnapshot','require','descriptor','digest','strict_json','encode','exact'}
nodes=[n for n in tree.body if isinstance(n,ast.Assign) or isinstance(n,(ast.FunctionDef,ast.ClassDef)) and n.name in names]
assert {n.name for n in nodes if isinstance(n,(ast.FunctionDef,ast.ClassDef))}==names
ns={'Path':PurePosixPath,'hashlib':hashlib,'json':json,'math':math,'re':re}
exec(compile(ast.Module(body=nodes,type_ignores=[]),'<unchanged V2 pure adapter>','exec'),ns)
assert ns['PYTHON']==canonical and ns['PYTHON_SHA']==real_sha
fictional=b'fictional canonical interpreter buffer; no binary opened\n';fictional_sha=sha(fictional)
ns['PYTHON_SHA']=fictional_sha
buffers={canonical:fictional}
for i in range(6):buffers[str(R/'fictional'/('native-input-'+str(i)))]=('fixture-'+str(i)).encode()
pins={p:sha(b) for p,b in buffers.items()}
native={'command_inputs_sha256':{alias:fictional_sha,**{p:h for p,h in pins.items() if p!=canonical}}}
memory=ns['Memory'](pins,buffers);snapshot=ns['RetainedSnapshot'](memory)
legacy=ast.parse(blobs[witness['legacy']['path']]);function=next(n for n in legacy.body if isinstance(n,ast.FunctionDef) and n.name=='legacy_predecessors')
loop=next(n for n in function.body if isinstance(n,ast.For) and ast.unparse(n.iter)=="native['command_inputs_sha256'].items()")
assert loop.lineno==338 and loop.body[0].lineno==339
scope={'snapshot':snapshot,'native':native,'inputs':{}}
try:exec(compile(ast.Module(body=[loop],type_ignores=[]),'<exact unchanged V6 lines338-339>','exec'),scope)
except Exception as exc:
 failure={'type':type(exc).__name__,'message':str(exc)}
else:raise AssertionError('V2 unexpectedly accepted the alias')
assert failure=={'type':'ValueError','message':'finite file domain'}
assert alias not in memory.pins and alias not in memory.buffers and alias not in memory.inputs
assert memory.pins==pins and memory.buffers==buffers
result={'schema':'persistent_string_promotion_v2_true_buffer_alias_refusal_v1',
 'expected_refusal_reproduced':True,'observed_failure':failure,'actual_metadata_witness':{'path':str(W),'sha256':WSHA},
 'materializer':witness['materializer'],'legacy_source':witness['legacy'],'callsite_lines':[338,339],
 'exact_extracted_callsite':ast.unparse(loop),'actual_native_map_has_exact_one_alias_difference':True,
 'fictional_buffers':{p:{'sha256':pins[p],'bytes':len(b)} for p,b in buffers.items()},
 'fictional_native_command_inputs':native['command_inputs_sha256'],
 'only_rebound_production_constant':'PYTHON_SHA','production_python_sha256':real_sha,'fictional_python_sha256':fictional_sha,
 'canonical_label_unchanged':canonical,'alias_label_unchanged':alias,'Memory_pins_buffers_inputs_unchanged':True,
 'checked_files':{p:sha(b) for p,b in blobs.items()},'actual_binary_or_alias_opened':False,
 'physical_alias_identity_observed':False,'actual_prepare_gate_or_guard_executed':False,'proof_acceptance':False,'full_port_complete':False}
target=P/'v2-alias-refusal.json'
with target.open('x') as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'expected_refusal_reproduced':True,'observed_failure':failure,'result':str(target),'sha256':sha(target.read_bytes()),'actual_binary_or_alias_opened':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
