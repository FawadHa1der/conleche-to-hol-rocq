"""Authorized finite six-record metadata check; no process/resource/archive operations."""
import ast,datetime,hashlib,json,math,os,re,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence';H=E/'hol-remaining100-success-portable-outer-source-v1'
HISTORY=E/'hol-remaining100-success-portable-binding-v1/historical-history.json'
HISTORY_SHA='8fbcb5d23b069dc80a00f091356fb7d25495164e008ed3362f63d521b8196835'
def select(tree,names,ns):
 nodes=[n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef)) and n.name in names]
 assert {n.name for n in nodes}==set(names)
 exec(compile(ast.Module(body=nodes,type_ignores=[]),'selected-metadata-only','exec',dont_inherit=True,optimize=0),ns)
ns={'Path':Path,'datetime':datetime,'hashlib':hashlib,'json':json,'math':math,'os':os,'re':re,'stat':stat}
tree=ast.parse((H/'launcher-draft.py').read_bytes())
for n in tree.body:
 if isinstance(n,ast.Assign):exec(compile(ast.Module(body=[n],type_ignores=[]),'source-constants','exec'),ns)
select(tree,('require','checked','reference','validate_retained_absence','history_reference','validate_history'),ns)
guard=ast.parse((E/'guard-hol-remaining100-completed-audit-v3.py').read_bytes())
g={'datetime':datetime,'re':re}
select(guard,('require','integer','timestamp','leader','identity_key','parse_observation','parse_fresh_proc_stat'),g)
worker=ast.parse((E/'hol-remaining100-success-preservation-source-v1/worker.py').read_bytes())
select(worker,('need','same','strict_json','lexical'),ns)
history=ns['strict_json'](ns['checked'](HISTORY,HISTORY_SHA))
refs={str(HISTORY):HISTORY_SHA}
for key in ('prior_absence','archive_root_observation','archive_receipt','archive_outer_outcome','archive_tool_collection'):
 ref=history[key];assert set(ref)=={'path','sha256'};assert ref['path'] not in refs;refs[ref['path']]=ref['sha256']
assert len(refs)==6
seen=set()
def finite_bytes(path,digest):
 assert refs.get(str(path))==digest,'outside exact six-record authorization'
 raw=ns['checked'](path,digest);assert len(raw)<=64*2**20
 seen.add(str(path));return raw
h={**g,'same':ns['same'],'strict_json':ns['strict_json'],'lexical':ns['lexical'],'file_bytes':finite_bytes}
leaders,pids=ns['validate_history'](history,h)
seen.add(str(HISTORY));assert seen==set(refs)
for path,digest in refs.items():finite_bytes(Path(path),digest)
result={'schema':'hol_remaining100_success_portable_retained_history_check_v1',
 'checked_files':refs,'exact_history_union_passed':True,'leaders':len(leaders),'controls':len(pids),
 'receipt_parent_in_control_union':True,'all_six_metadata_hashes_rechecked':True,
 'new_live_absence_observed':False,'archive_bytes_read_or_decoded':False,
 'original_producer_payload_read':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
with (H/'retained-history-check-v1.json').open('x') as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({k:v for k,v in result.items() if k!='checked_files'},sort_keys=True))
