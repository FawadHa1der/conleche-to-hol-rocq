"""Finite source-only builder; only retained source/control reads, no dispatch."""
import hashlib,json
from pathlib import Path
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-portable-source-v1')
loader_path=H.parent/'hol-remaining100-success-preservation-source-v1/exact-source-dispatch-guard.py.txt'
loader=loader_path.read_text();assert hashlib.sha256(loader.encode()).hexdigest()=='3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694'
deps=json.loads((H/'source-dependencies.json').read_bytes())['source_only_dependencies']
template_path=H.parent/'hol-remaining100-success-preservation-outer-source-v2/outer-command-template.json'
template_raw=template_path.read_bytes();assert hashlib.sha256(template_raw).hexdigest()==deps[str(template_path)]
worker=(H/'worker.py').read_bytes();worker_sha=hashlib.sha256(worker).hexdigest()
raw=(H/'recipe-body.py.txt').read_text()+'\nWORKER_SHA='+repr(worker_sha)+'\nLOADER='+repr(loader)+'\nLOADER_SHA='+repr(hashlib.sha256(loader.encode()).hexdigest())+'\nOUTER_TEMPLATE='+repr(json.loads(template_raw))+'\n'
compile(raw,str(H/'make-recipe.py'),'exec',dont_inherit=True,optimize=0)
with (H/'make-recipe.py').open('x') as f:f.write(raw)
with (H/'exact-source-dispatch-guard.py.txt').open('x') as f:f.write(loader)
binding={'schema':'hol_remaining100_success_portable_root_bindings_v1','issuer':'root','recorded_utc':None,
 'archive':None,'producer_receipt':None,'outer_argv':None,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False,
 **{k:None for k in ('producer_manifest','inventory_before','inventory_after','outer_outcome','outer_transcript','tool_collection','root_observation','root_activation')}}
with (H/'root-bindings-template.json').open('x') as f:json.dump(binding,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'worker_sha256':worker_sha,'recipe_builder_sha256':hashlib.sha256(raw.encode()).hexdigest(),'actual_bindings':None,'operational_calls':False},sort_keys=True))
