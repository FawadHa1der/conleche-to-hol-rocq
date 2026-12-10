"""Source-only counterexample: fictional file alias, unchanged retained predicates."""
import ast
import hashlib
import json
from pathlib import Path
import tempfile

ROOT=Path('/workspace/conleche-to-hol-rocq')
C=ROOT/'verification/cloud';E=C/'evidence'
OUT=E/'persistent-string-promotion-gate-materialization-independent-source-v1'
PINS={
 str(C/'hol_remaining100_snapshot_v2.py'):'33f8e49a9fa0b7e3e96d9e05004236a213bf418c6bcf3a8879bc64ec384a35aa',
 str(E/'launch-persistent-string-promotion-actual-v8.py'):'8618c9df51015b1215d8d374a443c88be3937d981ea8123d6562c7b98ecffcc1',
 str(E/'run-persistent-string-promotion-guard-v8.py'):'616c17459a62591ea81744115d01c20561ad0ea1bc41264abf94a2236fd20c6b',
 str(E/'persistent-string-promotion-recovery-gate-source-v8/recovery_operational_v8.py'):'bf174f0efc624744185db32f75a1abc375f6d8d6386eec45a5123e1ed75a4204',
 str(E/'persistent-string-promotion-boundary-selection-v2/attempt01/alias-counterexample-v1.json'):'dd900fec90d2fd087b419255c502ea0d2e8b75f2ff7abb42f8d39f4e6a772f0d',
}
def require(v,m):
    if not v:raise ValueError(m)
def read(p):
    p=Path(p);raw=p.read_bytes();require(hashlib.sha256(raw).hexdigest()==PINS[str(p)],'source/control changed');return raw
def module(p):
    namespace={'__name__':'_source_only_witness','__file__':str(p)}
    exec(compile(read(p),str(p),'exec',dont_inherit=True,optimize=0),namespace)
    return namespace
snapshot=module(C/'hol_remaining100_snapshot_v2.py')
outer_path=E/'launch-persistent-string-promotion-actual-v8.py'
tree=ast.parse(read(outer_path))
functions={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
legacy=functions['legacy_predecessors'];preflight=functions['preflight_v7']
legacy_loop=[n for n in legacy.body if isinstance(n,ast.For)]
require(len(legacy_loop)==1,'unique retained native normalization loop')
legacy_loop=legacy_loop[0]
require(ast.unparse(legacy_loop.iter)=="native['command_inputs_sha256'].items()",'exact native loop')
legacy_following=legacy.body[legacy.body.index(legacy_loop)+1]
require(ast.unparse(legacy_following).startswith("require(same_json(nr['inputs'], inputs)"),'exact native receipt comparison')
closure=[n for n in preflight.body if isinstance(n,ast.For)and ast.unparse(n.iter)=='snapshot.files.items()']
require(len(closure)==1,'unique actual outer input-closure loop')
closure=closure[0]
require(ast.unparse(closure.body[0].value.args[0])=="path == str(canonical) or gate['input_refs'].get(path) == digest",'unchanged lexical closure predicate')
legacy_code=compile(ast.Module(body=[legacy_loop,legacy_following],type_ignores=[]),str(outer_path),'exec')
closure_code=compile(ast.Module(body=[closure],type_ignores=[]),str(outer_path),'exec')
recovery=module(E/'persistent-string-promotion-recovery-gate-source-v8/recovery_operational_v8.py')
metadata=json.loads(read(E/'persistent-string-promotion-boundary-selection-v2/attempt01/alias-counterexample-v1.json'))
require(metadata['exact_native_input_difference_is_only_alias']is True and metadata['normalization_matches_actual_receipt_map']is True,'retained metadata scope')
require(metadata['Python_binary_or_alias_opened']is False and metadata['physical_alias_identity_checked']is False,'no historical physical alias claim')
guard_tree=ast.parse(read(E/'run-persistent-string-promotion-guard-v8.py'))
guard_functions={n.name:n for n in guard_tree.body if isinstance(n,ast.FunctionDef)}
guard_recovery=guard_functions['main_v7']
require(not any(isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='predecessors'for n in ast.walk(guard_recovery)),'guard recovery route does not execute predecessors')
require(not any(isinstance(n,ast.Attribute)and n.attr=='files'for n in ast.walk(guard_recovery)),'guard recovery main has no Snapshot.files loop')
with tempfile.TemporaryDirectory(prefix='v8-alias-closure-fictional-',dir='/tmp')as directory:
    work=Path(directory);canonical_file=work/'fictional-python3.12';alias_file=work/'fictional-python3'
    payload=b'fictional canonical interpreter content\n';canonical_file.write_bytes(payload);alias_file.symlink_to(canonical_file.name)
    sha=hashlib.sha256(payload).hexdigest();s=snapshot['Snapshot']()
    policy={'fictional_policy':True};nr={'inputs':{str(canonical_file):sha},'policy':policy}
    scope={'snapshot':s,'native':{'command_inputs_sha256':{str(alias_file):sha},'runner_policy':policy},'inputs':{},'nr':nr,'same_json':snapshot['same_json'],'require':require}
    exec(legacy_code,scope)
    require(scope['inputs']==nr['inputs'],'normalized receipt map passes')
    require(s.files=={str(alias_file):sha},'real Snapshot retains the lexical alias key')
    gate={'input_refs':{str(canonical_file):sha}}
    closure_scope={'snapshot':s,'canonical':work/'fictional-gate.json','gate':gate,'require':require}
    refused=None
    try:exec(closure_code,closure_scope)
    except ValueError as error:refused=str(error)
    require(refused is not None and refused.endswith(str(alias_file)),'unchanged actual outer closure must refuse')
    # This positive control demonstrates that the rejection is solely the
    # missing lexical key; it is NOT a permitted real gate map or a proposal.
    closure_scope['gate']={'input_refs':{str(canonical_file):sha,str(alias_file):sha}}
    exec(closure_code,closure_scope)
    terminal=s.finish()
    fictional={'receipt_normalization_passed':True,'snapshot_lexical_key_retained':True,'canonical_only_closure_refused':True,'refusal':refused,'forbidden_alias_map_positive_control_passed':True,'snapshot_terminal_file_count':terminal['file_count'],'payload_sha256':sha,'payload_bytes':len(payload)}
canonical=metadata['canonical'];alias=metadata['alias']
recovery['Inputs'](None,None,{canonical['path']:canonical['sha256']},json.loads)
alias_refusal=None
try:recovery['Inputs'](None,None,{alias['path']:alias['sha256']},json.loads)
except ValueError as error:alias_refusal=str(error)
require(alias_refusal=='finite input path domain','unchanged V8 input domain rejects known Python alias without reading it')
record={'schema':'persistent_string_promotion_v8_actual_outer_alias_closure_source_counterexample_v1','scope':'unchanged source and fictional filesystem only; no actual alias/interpreter, gate, guard, outer, prepare, proof or process scan executed','checked_files':PINS,'legacy_normalization_loop_line':legacy_loop.lineno,'actual_outer_closure_line':closure.lineno,'actual_outer_closure_predicate':ast.unparse(closure.body[0].value.args[0]),'retained_metadata_alias':alias,'retained_metadata_canonical':canonical,'fixture':fictional,'canonical_unread_Inputs_constructor_passed':True,'alias_unread_Inputs_constructor_refusal':alias_refusal,'guard_recovery_executes_helpers_and_outer_without_Snapshot_override':True,'actual_alias_or_binary_read':False,'actual_guard_or_outer_executed':False,'actual_gate_written':False,'actual_proof_command_created':False,'frozen_sources_modified':False,'source_dispatch_blocker_demonstrated':True,'proof_acceptance':False,'full_port_complete':False}
target=OUT/'outer-alias-closure-witness.json'
raw=(json.dumps(record,indent=2,sort_keys=True)+'\n').encode()
with target.open('xb')as stream:stream.write(raw)
print(json.dumps({'witness':str(target),'sha256':hashlib.sha256(raw).hexdigest(),'canonical_only_closure_refused':True,'actual_alias_or_binary_read':False,'full_port_complete':False},sort_keys=True))
