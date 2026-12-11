"""Add only retained capture controls to the immutable V5 finite selection."""
import copy, datetime, hashlib, json, re, stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-boundary-selection-v6'
OLD=E/'persistent-string-promotion-boundary-selection-v5/boundary-bindings.draft.json'
OLD_SHA='6d61028a536f0d37b55debaeea0c9010c6ee31fc03ab6e63940eca89ee80db58'
CANON=str(R/'rocq/AguaLArenaPoolCopy0Loop.v');BEFORE=str(E/'pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v')
OLD_SOURCE='5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f';NEW_SOURCE='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6'
pins={};reads={};origins={};redirects=[]
def add(path,sha,why):
    path=str(path)
    if path.startswith('verification/cloud/'):
        absolute=str(R/path);assert pins.get(absolute)==sha,(path,sha,why,'relative descriptor must repeat an already declared absolute pin')
        path=absolute
    assert path.startswith('/') and str(Path(path))==path and '..'not in Path(path).parts and re.fullmatch('[0-9a-f]{64}',sha),(path,sha,why)
    if (path,sha)==(CANON,OLD_SOURCE):path=BEFORE;redirects.append(why)
    assert path not in pins or pins[path]==sha,(path,pins.get(path),sha,why)
    pins[path]=sha;origins.setdefault(path,[]).append(why)
def add_map(values,why):
    assert type(values)is dict
    for p,s in values.items():add(p,s,why)
def read(path,sha=None,why='explicit retained metadata/source control'):
    p=Path(path);assert str(p).startswith(str(C)+'/')
    assert p.suffix in ('.json','.jsonl','.py','.md','.txt'),p
    b=p.read_bytes();assert len(b)<=16*2**20,p;actual=hashlib.sha256(b).hexdigest()
    assert sha is None or actual==sha,(str(p),sha,actual)
    add(p,actual,why);reads[str(p)]={'sha256':actual,'bytes':len(b),'scope':'retained JSON/journal metadata or explicitly selected source control'}
    return b
def doc(path,sha=None,why='explicit retained JSON metadata'):return json.loads(read(path,sha,why))
def save(name,value):
    p=H/name;b=(json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
    with p.open('xb')as f:f.write(b)
    return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
old=doc(OLD,OLD_SHA,'immutable V5 binding')
assert len(old)==17 and len(old['input_refs'])==4282 and len(old['post_disposition_jobs'])==5
add_map(old['input_refs'],'all immutable V5 input references unchanged')
roots={
 'persistent-string-promotion-boundary-preparation-failure-root-disposition-v2.json':'33aa5807ab3a1ad92c9fb84f636f38efd9d4a0a17410ea7d48e860da4f63413f',
 'persistent-string-promotion-boundary-preparation-root-source-review-v4.json':'fbfd750c4fc44c675dbfe2861b5b15f5c335aa4f10c2316f81978d47b70da0d7',
 'persistent-string-promotion-boundary-selection-root-draft-review-v4.json':'bdd168974b1d5d421361b13def4c1602d10d88bbf016a2b75c35e56075072559',
 'persistent-string-promotion-boundary-selection-independent-review-v5.json':'dd94a034a23d373027df4e4d8ad577d9be0931cbd5e5fcbb9c3607ac807c4a42',
 'persistent-string-promotion-boundary-preparation-template-correction-independent-review-v4.json':'4c92f38d5b99d95bdb72052327745f8550d63e3386252fa2fe036706e80a215b',
}
root_docs={name:doc(C/name,sha,'root/independent retained control')for name,sha in roots.items()}
for name,d in root_docs.items():add_map(d['checked_files'],name+' declared checked files')
failure=root_docs['persistent-string-promotion-boundary-preparation-failure-root-disposition-v2.json']
assert len(failure['checked_files'])==16 and failure['actual_tool_session']==43674 and failure['actual_tool_terminal_exit_code']==1
assert failure['ordinary_proof_or_audit_command_job_created']is False and failure['prepared_output_directory_created']is False
assert failure['required_ordinary_history_groups']==351 and failure['required_ordinary_history_controls']==33
assert failure['full_port_complete']is False and failure['proof_acceptance']is False
launch=E/'persistent-string-promotion-boundary-preparation-root-launch-v5'
launch_names=['command-request.json','confirm-preparation.py','failure-review-tool-collection.json','issue-request.pre-correction.py','issue-request.py','poll-001.json','request-issuance-tool-collection.json','resource-observation.json','review-failure.py','start.json','tool-terminal-collection.json']
for name in launch_names:read(launch/name,pins.get(str(launch/name)),'finite eleven retained root-launch controls')
assert pins[str(launch/'failure-review-tool-collection.json')]=='3dee6203ca851443a4c920013cbe64408067e676669a12aeff9c3e7ba70db2e8'
assert pins[str(launch/'tool-terminal-collection.json')]=='23d6c429f3c465e17cbee8da3db37d404bbecb7297ddb3a7f684f4a89ce500d9'

# Close declared maps and direct descriptors in new JSON controls only. The old
# payload set is retained as labels and is never opened by this metadata pass.
processed=set()
while True:
    pending=sorted(p for p in pins if p not in old['input_refs'] and p not in processed and p.endswith('.json'))
    if not pending:break
    assert len(processed)+len(pending)<=512
    for p in pending:
        value=doc(p,pins[p],'new finite metadata control closure');processed.add(p)
        if type(value)is not dict:continue
        for key in ('checked_files','files','pins'):
            mapping=value.get(key)
            if type(mapping)is not dict:continue
            for q,v in mapping.items():
                if type(q)is str and q.startswith('/')and type(v)is str and re.fullmatch('[0-9a-f]{64}',v):add(q,v,p+':'+key)
                elif type(v)is dict and type(v.get('path'))is str and type(v.get('sha256'))is str and re.fullmatch('[0-9a-f]{64}',v['sha256']):add(v['path'],v['sha256'],p+':'+key)
        for key,ref in value.items():
            if type(ref)is dict and type(ref.get('path'))is str and type(ref.get('sha256'))is str and re.fullmatch('[0-9a-f]{64}',ref['sha256']):add(ref['path'],ref['sha256'],p+':'+key)

attempt=E/'persistent-string-promotion-boundary-preparation-v5'
attempt_names=['checked-input-refs.json','declared-input-refs.json','first-pass.jsonl','input-inventory.json','metadata-capture.json','outcome.json','source-arguments.json']
for name in attempt_names:read(attempt/name,failure['checked_files'][str(attempt/name)],'exact seven failed-attempt metadata files')
collection=doc(launch/'tool-terminal-collection.json',pins[str(launch/'tool-terminal-collection.json')])
outcome=doc(attempt/'outcome.json',pins[str(attempt/'outcome.json')])
assert len(collection)==11 and collection['session_id']==43674 and collection['tool_result']['exit_code']==1 and collection['tool_result']['chunk_id']=='9132fb'
assert json.loads(collection['tool_result']['output'])==outcome
assert outcome['captured_input_count']==2337 and outcome['captured_input_bytes']==635171883 and outcome['second_full_read_count']==0 and outcome['final_identity_check_count']==0
assert outcome['full_production_prepare_returned']is False and outcome['fixed_outputs_complete']is False
assert old['input_refs']==doc(attempt/'declared-input-refs.json',pins[str(attempt/'declared-input-refs.json')])
history_path=E/'persistent-string-promotion-boundary-selection-v5/history-selection-v2.json'
history=doc(history_path,'a5dcbf8fc7d425fdc517a9d797fe1a5263a0ddc581cae078379841e77a3afec4','accepted exact ordered history metadata')
assert history['jobs']==old['post_disposition_jobs'] and history['control_pids']==old['all_known_control_pids']
assert len(history['leaders'])==351 and len(history['control_pids'])==33 and history['post_disposition_sessions']==[35992,46479,72360,87689]
assert all(pins[p]==sha for p,sha in old['input_refs'].items())
assert pins[CANON]==NEW_SOURCE and pins[BEFORE]==OLD_SOURCE
assert pins[str(E/'persistent-string-promotion-boundary-builder-source-v5/materialize_boundary.py')]=='43efb916bc0ecc66a704a8bf9ad2314df7a9eb0a8577308126f287f6c0e87037'
assert len(pins)<=8192 and str(H/'boundary-bindings.draft.json')not in pins
for name in ('post-disposition-history.json','root-one-shot-gate.json','preparation-result.json'):assert str(E/'persistent-string-promotion-boundary-bindings-v5'/name)not in pins
closure=save('finite-metadata-closure.json',{'schema':'persistent_string_promotion_v6_finite_metadata_selection_closure_v1','pins':dict(sorted(pins.items())),'origins':dict(sorted(origins.items())),
 'baseline':{'path':str(OLD),'sha256':OLD_SHA},'baseline_inputs_unchanged':True,'input_count':len(pins),'added_count':len(set(pins)-set(old['input_refs'])),'historical_redirect_origins':redirects,
 'failed_capture_is_not_ordinary_command_job':True,'actual_prepare_executed':False,'selected_payload_contents_read':False,'proof_acceptance':False,'full_port_complete':False})

# The complete finite selection is fixed above before the first leaf stat.
rows={}
for p in sorted(pins):
    path=Path(p);s=path.lstat()
    assert path.is_absolute()and str(path)==str(path.resolve(strict=True))and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and 0<=s.st_size<=256*2**20,p
    for parent in path.parents:
        assert stat.S_ISDIR(parent.lstat().st_mode)and str(parent)==str(parent.resolve(strict=True))
    rows[p]={k:getattr(s,'st_'+k)for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')}
total=sum(row['size']for row in rows.values());assert total<=2*2**30
now=datetime.datetime.now(datetime.timezone.utc).isoformat();assert datetime.datetime.fromisoformat(now)>datetime.datetime.fromisoformat(failure['recorded_utc'])
binding=copy.deepcopy(old);binding['recorded_utc']=now;binding['input_refs']=dict(sorted(pins.items()))
assert len(binding)==17 and all(binding[k]==old[k]for k in old if k not in ('recorded_utc','input_refs'))
binding_ref=save('boundary-bindings.draft.json',binding)
census=save('leaf-size-metadata-final.json',{'schema':'persistent_string_promotion_v6_finite_leaf_stat_census_v1','recorded_utc':now,'binding':binding_ref,'input_count':len(pins),'total_stat_bytes':total,
 'file_cap':8192,'leaf_cap':256*2**20,'total_cap':2*2**30,'leaves':rows,'explicit_closure_before_stat':closure,'selected_payload_contents_read':False,'current_payload_hashes_verified':False,'proof_acceptance':False,'full_port_complete':False})
history['binding']=binding_ref
history_ref=save('history-selection.json',history)
metadata_ref=save('verified-metadata-reads.json',{'schema':'persistent_string_promotion_v6_selection_metadata_reads_v1','files':reads,'selected_payload_contents_read':False,'actual_prepare_executed':False,'process_scan_performed':False,'proof_lock_acquired':False,'proof_acceptance':False,'full_port_complete':False})
summary=save('selection-summary.json',{'schema':'persistent_string_promotion_v6_selection_summary_v1','binding':binding_ref,'finite_closure':closure,'stat_census':census,'metadata_reads':metadata_ref,'history_selection':history_ref,
 'input_count':len(pins),'total_stat_bytes':total,'baseline_input_count':4282,'added_input_count':len(set(pins)-set(old['input_refs'])),'jobs':5,'leaders':351,'controls':33,
 'failed_capture_session':43674,'failed_capture_terminal_exit':1,'failed_capture_added_as_ordinary_job':False,'ordinary_history_unchanged':True,
 'actual_prepare_called':False,'selected_payload_contents_read':False,'root_and_independent_metadata_review_pending':True,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'binding':binding_ref,'summary':summary,'census':census,'input_count':len(pins),'total_stat_bytes':total,'leaders':351,'controls':33,'selected_payload_contents_read':False},indent=2))
