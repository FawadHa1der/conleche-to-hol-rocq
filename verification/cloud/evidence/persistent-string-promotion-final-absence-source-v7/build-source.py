"""Closed source-only collector derivation. Never execute the collector or scan."""
import ast
import difflib
import hashlib
import json
from pathlib import Path

R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
OLD=E/'persistent-string-promotion-final-absence-source-v6'
HERE=E/'persistent-string-promotion-final-absence-source-v7'
OLD_SHA='39ac29853c0eb91635a20469e5d3fb5fa03f35917bd2eb037ab5ae770c5a8266'
CHANGES={
 'SELF':"E/'persistent-string-promotion-final-absence-source-v7/collector.py'",
 'OUT':"E/'persistent-string-promotion-final-absence-v8'",
 'ACTIVATION':"C/'persistent-string-promotion-final-absence-root-disposition-v8.json'",
 'ROOT_REVIEW':"C/'persistent-string-promotion-final-absence-root-source-review-v7.json'",
 'PREPARED':"E/'persistent-string-promotion-boundary-bindings-v10/preparation-result.json'",
 'HISTORY':"E/'persistent-string-promotion-boundary-bindings-v10/post-disposition-history.json'",
 'PREPARATION_FIELDS':repr('schema history history_ref complete_input_refs leaders required_absent_pids latest_history_utc post_disposition_sessions archive_representation historical_representation physical_identity_or_current_absence_observed gate_issued compiler_launch_authorized proof_acceptance full_port_complete'),
}
LITERALS={
 "value['schema']=='persistent_string_promotion_v8_boundary_preparation_v1'":"value['schema']=='persistent_string_promotion_v13_boundary_preparation_v1'",
 "value['post_disposition_sessions'],[20696,35992,42707,46293,46479,64642,70628,72360,73700,87689]":"value['post_disposition_sessions'],[20696,35992,42707,46293,46479,48634,64642,70628,72360,73700,87576,87689]",
 'len(leaders)==585':'len(leaders)==704',
 'len(pids)==59':'len(pids)==68',
}
HISTORY_PINS={
 str(E/'persistent-string-promotion-generation7-completed-history-prefix-v1/history.json'):'ca3a3e78aeed9f9671a38960ca34c1e8c4f5455c1eb7a43d1dfe0dde36fc32e5',
 str(E/'persistent-string-promotion-generation7-completed-history-prefix-v1/vectors.json'):'4bd2207bab32d35e28e47b6a5f96233cf98148705deeaf7a2a6f6fb4d7055525',
 str(E/'persistent-string-promotion-generation7-completed-history-prefix-independent-v1/review.json'):'9b1a2ed6aade500ad5a46aa82bfe1a371df6b1fb1f3dae68f9196ecc60d2240c',
}

def digest(raw):return hashlib.sha256(raw).hexdigest()
def encode(value):return (json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def save(path,raw):
    with path.open('xb')as stream:stream.write(raw)
    return {'path':str(path),'sha256':digest(raw)}
def record(path,value):return save(path,encode(value))
def key(node):return ast.dump(node,include_attributes=False)
def assignment(node):return node.targets[0].id if isinstance(node,ast.Assign)and len(node.targets)==1 and isinstance(node.targets[0],ast.Name)else None

def rewrite(source):
    raw=source;offsets=[0]
    for line in raw.splitlines(keepends=True):offsets.append(offsets[-1]+len(line))
    edits=[];seen=[]
    for node in ast.parse(raw).body:
        name=assignment(node)
        if name in CHANGES:
            seen.append(name);edits.append((offsets[node.lineno-1]+node.col_offset,offsets[node.end_lineno-1]+node.end_col_offset,(name+'='+CHANGES[name]).encode()))
    assert sorted(seen)==sorted(CHANGES)
    for start,end,value in sorted(edits,reverse=True):raw=raw[:start]+value+raw[end:]
    for old,new in LITERALS.items():assert raw.count(old.encode())==1;raw=raw.replace(old.encode(),new.encode())
    before=ast.parse(source);after=ast.parse(raw)
    defs=lambda tree:{n.name:n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
    a,b=defs(before),defs(after);assert a.keys()==b.keys()
    assert [name for name in a if key(a[name])!=key(b[name])]==['validate_prepared']
    for name in a:
        if name!='validate_prepared':assert ast.get_source_segment(source.decode(),a[name])==ast.get_source_segment(raw.decode(),b[name])
    prior=ast.get_source_segment(source.decode(),a['validate_prepared']);current=ast.get_source_segment(raw.decode(),b['validate_prepared'])
    for old,new in LITERALS.items():assert current.count(new)==1;current=current.replace(new,old)
    assert current==prior
    rest=lambda tree:[key(n)for n in tree.body if assignment(n)not in CHANGES and not(isinstance(n,ast.FunctionDef)and n.name=='validate_prepared')]
    assert rest(before)==rest(after)
    return raw,{'changed_assignments':CHANGES,'changed_function':'validate_prepared','exact_literal_changes':LITERALS,'unchanged_definitions':[name for name in a if name!='validate_prepared'],'other_module_AST_identical':True,'unchanged_definitions_byte_identical':True,'validate_prepared_inverse_substitution_byte_identical':True,'scan_parser_chronology_caps_and_source_pins_unchanged':True,'historical_representation_is_required_opaque_root_accepted_metadata':True}

def substitute(value,mapping):
    if type(value)is str:return mapping.get(value,value)
    if type(value)is list:return [substitute(item,mapping)for item in value]
    if type(value)is dict:return {name:substitute(item,mapping)for name,item in value.items()}
    return value

def main():
    freeze_raw=(OLD/'freeze.json').read_bytes();assert digest(freeze_raw)=='5729baf7237bd5752894f5e751c4ba22fd2291af87991c60bab12fe032ef0c30'
    assert json.loads(freeze_raw)['collector']['sha256']==OLD_SHA
    baseline=(OLD/'collector.py').read_bytes();assert digest(baseline)==OLD_SHA
    retained=[]
    for path,sha in HISTORY_PINS.items():
        raw=Path(path).read_bytes();assert digest(raw)==sha;retained.append(json.loads(raw))
    history,vectors,review=retained
    sessions=sorted(job['session_id']for job in history['jobs']if job['session_id']is not None)
    assert len(history['jobs'])==13 and sum(job['session_id']is None for job in history['jobs'])==1
    assert sessions==[20696,35992,42707,46293,46479,48634,64642,70628,72360,73700,87576,87689]
    assert len(vectors['leaders'])==review['leader_count']==704
    assert len(vectors['required_absent_pids'])==len(history['all_known_control_pids'])==review['control_count']==68
    assert review['source_metadata_review_passed']is True and review['blocking_findings']==[]
    assert review['history']['sha256']==HISTORY_PINS[str(E/'persistent-string-promotion-generation7-completed-history-prefix-v1/history.json')]
    assert review['vectors']['sha256']==HISTORY_PINS[str(E/'persistent-string-promotion-generation7-completed-history-prefix-v1/vectors.json')]
    output,conservation=rewrite(baseline);source=save(HERE/'collector.py',output)
    mapping={str(OLD/'collector.py'):source['path'],OLD_SHA:source['sha256'],
      str(C/'persistent-string-promotion-final-absence-root-disposition-v7.json'):str(C/'persistent-string-promotion-final-absence-root-disposition-v8.json'),
      str(C/'persistent-string-promotion-final-absence-root-source-review-v6.json'):str(C/'persistent-string-promotion-final-absence-root-source-review-v7.json'),
      str(E/'persistent-string-promotion-boundary-bindings-v7/preparation-result.json'):str(E/'persistent-string-promotion-boundary-bindings-v10/preparation-result.json'),
      str(E/'persistent-string-promotion-final-absence-root-launch-v7/tool-terminal-collection.json'):str(E/'persistent-string-promotion-final-absence-root-launch-v8/tool-terminal-collection.json'),
      str(E/'persistent-string-promotion-final-absence-v7/outcome.json'):str(E/'persistent-string-promotion-final-absence-v8/outcome.json')}
    oldpins={'command-template.json':'e5c7ba843329f498362bd815e9686ddd4cdb8816b469b84c5f5644c75d88182c','root-disposition-template.json':'f031a455a6529ae575aa48f7eda9674c46a873c7e68c198544e8df2d5573e873','terminal-collection-contract.json':'c8491036b3eda93aefba71cd970659421f7b41d4dd12920d49de883af437f3d6'}
    templates={}
    for name,sha in oldpins.items():
        raw=(OLD/name).read_bytes();assert digest(raw)==sha;value=substitute(json.loads(raw),mapping)
        if name=='terminal-collection-contract.json':
            assert value['preparation_result_field_count']==14;value['preparation_result_field_count']=15
        templates[name]=record(HERE/name,value)
    record(HERE/'conservation.json',conservation)
    save(HERE/'collector-delta.diff',''.join(difflib.unified_diff(baseline.decode().splitlines(True),output.decode().splitlines(True),fromfile=str(OLD/'collector.py'),tofile=source['path'])).encode())
    result={'schema':'persistent_string_promotion_final_absence_source_generation_v7','source':source,'predecessor':{'path':str(OLD/'collector.py'),'sha256':OLD_SHA},'templates':templates,'retained_history_source_pins':HISTORY_PINS,'twelve_positive_sessions':sessions,'full_history_jobs':13,'genuine_null_session_preserved_by_preparation':True,'leader_count':704,'control_pid_count':68,'preparation_schema':'persistent_string_promotion_v13_boundary_preparation_v1','preparation_result_field_count':15,'historical_representation_scope':'Opaque required field in SHA-bound root-accepted prepared result; not used for leader/control/absence/accounting authority and not independently revalidated.','actual_prepared_history_sha256':None,'actual_preparation_or_scan_performed':False,'source_review_passed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
    record(HERE/'source-generation.json',result);print(json.dumps(result,sort_keys=True))

if __name__=='__main__':main()
