"""Concrete V5 metadata selection; finite leaf stat only, never payload reads."""
import ast,copy,datetime,hashlib,json,re,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-boundary-selection-v5'
OLD=E/'persistent-string-promotion-boundary-selection-v4/boundary-bindings.draft.json'
OLD_SHA='f77f22a5a8704e08cb94147db6ff266827e0956edeef939d654d55c0e98dd284'
CANON=str(R/'rocq/AguaLArenaPoolCopy0Loop.v');BEFORE=str(E/'pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v')
OLD_SOURCE='5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f';NEW_SOURCE='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6'
reads={};pins={};origins={};redirects=[]


def add(path,sha,why):
    path=str(path)
    assert path.startswith('/') and str(Path(path))==path and '..' not in Path(path).parts and re.fullmatch('[0-9a-f]{64}',sha)
    if path==CANON and sha==OLD_SOURCE:
        redirects.append(why);path=BEFORE
    if path in pins:assert pins[path]==sha,(path,pins[path],sha,why)
    pins[path]=sha;origins.setdefault(path,[]).append(why)


def add_map(mapping,why):
    assert type(mapping)is dict
    for path,sha in mapping.items():add(path,sha,why)


def read(path,sha,why):
    path=Path(path)
    assert path.suffix=='.json' or path==E/'persistent-string-promotion-boundary-builder-source-v5/materialize_boundary.py'
    assert str(path).startswith(str(C)+'/') or (str(path).startswith('/workspace/.proof-native/') and path.name=='receipt.json')
    raw=path.read_bytes();assert len(raw)<=16*2**20 and hashlib.sha256(raw).hexdigest()==sha,(str(path),'metadata/source pin')
    reads[str(path)]={'sha256':sha,'bytes':len(raw),'scope':'JSON metadata or explicitly named materializer source only'}
    add(path,sha,why)
    return raw


def doc(path,sha,why):return json.loads(read(path,sha,why))
def byref(value,why):return doc(value['path'],value['sha256'],why)
def save(name,value):
    raw=(json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode();path=H/name
    with path.open('xb')as out:out.write(raw)
    return {'path':str(path),'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)}


old=doc(OLD,OLD_SHA,'preserved_V9_selection')
assert len(old)==17 and len(old['input_refs'])==2988 and len(old['post_disposition_jobs'])==2
add_map(old['input_refs'],'all_old_V9_refs_except_exact_historical_Loop_pair')
builder_path=E/'persistent-string-promotion-boundary-builder-source-v5/materialize_boundary.py'
builder_sha='43efb916bc0ecc66a704a8bf9ad2314df7a9eb0a8577308126f287f6c0e87037'
tree=ast.parse(read(builder_path,builder_sha,'final_V5_materializer_source'))
sources=ast.literal_eval(next(node.value for node in tree.body if isinstance(node,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='SOURCES'for t in node.targets)))
for name,(path,sha)in sources.items():add(path,sha,'V5_SOURCES:'+name)
plan=doc(*sources['plan'],'V10_current_plan')
assert plan['source_modules']==694 and plan['expected_reuse']==577 and plan['expected_fresh']==117
add_map(plan['source_inputs'],'V10_all_declared_current_source_inputs')
assert pins[CANON]==NEW_SOURCE and pins[BEFORE]==OLD_SOURCE


def reviewed(path,sha,label):
    value=doc(path,sha,label)
    assert value['source_review_passed']is True and value['proof_acceptance']is False and value['full_port_complete']is False
    if 'blocking_findings'in value:assert value['blocking_findings']==[]
    add_map(value['checked_files'],label+'_checked_map')
    peer_ref=value.get('independent_source_review') or value.get('independent_review')
    if type(peer_ref)is dict:
        peer=byref(peer_ref,label+'_independent_review')
        if 'checked_files'in peer:add_map(peer['checked_files'],label+'_independent_checked_map')
    return value


dispatch_root=reviewed(*sources['source_root'],'V10_root_clearance')
dispatch_peer=doc(*sources['source_peer'],'V10_peer_clearance');add_map(dispatch_peer['checked_files'],'V10_peer_checked_map')
builder_review=reviewed(C/'persistent-string-promotion-boundary-builder-root-source-review-v5.json','da66045b9ed8f9f6bfdba74a6b1875a5cac07ae8e55d6a8ac99caf88105aed72','V5_materializer_root_clearance')
archive_roots={
 'v1':reviewed(C/'persistent-string-promotion-generation4-preservation-root-source-review-v1.json','d4b7c20165e6aacd349117b74aeb6b19c55865164c3dc8548e72d5c314682393','archive_V1_root_clearance'),
 'v2':reviewed(C/'persistent-string-promotion-generation4-preservation-root-source-review-v2.json','67d4c84b6e8ae3c197cf4621c175e8f3801aad53b257e1ba706e227d5de856f3','archive_V2_root_clearance'),
}
root_refs={
 'proof':{'path':str(C/'persistent-string-promotion-generation4-failure-preservation-root-disposition-v1.json'),'sha256':'44bb7ca413a9e34cc809935f3fccf20de15be7881c905776f4f79be8a2af1c08'},
 'archive':{'path':str(C/'persistent-string-promotion-generation4-preservation-attempt01-root-preserved-disposition-v1.json'),'sha256':'7000d5d78a4cbd2d2306380502a4b8800ed05d533ca4996e1f3fa58c6cfa6dbc'},
}
dispositions={k:byref(v,'exact13_root_preservation_'+k)for k,v in root_refs.items()}
peers={}
for key,value in dispositions.items():
    assert len(value)==13 and value['schema']=='persistent_string_promotion_later_failure_preservation_v7'
    assert value['whole_generation_preserved']is True and value['originals_unchanged']is True and value['usable_as_origin']is False
    assert value['proof_acceptance']is False and value['full_port_complete']is False and value['preserved_by_sessions']==[46479]
    peers[key]=byref(value['independent_review'],'exact13_peer_preservation_'+key)
    assert len(peers[key])==13 and peers[key]['blocking_findings']==[]
    add_map(peers[key]['checked_files'],'exact13_peer_preservation_'+key+'_checked_map')
assert dispositions['proof']['failed_session']==35992 and dispositions['archive']['failed_session']is None
manifest=byref(dispositions['proof']['whole_generation_manifest'],'whole_V4_manifest_metadata')
assert dispositions['proof']['whole_generation_manifest']==dispositions['archive']['whole_generation_manifest']
archive_ref=manifest['archive'];add(archive_ref['path'],archive_ref['sha256'],'whole_V4_archive_descriptor_only_no_payload_read')
parent=Path(dispositions['proof']['whole_generation_manifest']['path']).parent
add(parent/'inventory-before.json',manifest['inventory_before_sha256'],'whole_V4_inventory_before_descriptor_only')
add(parent/'inventory-after.json',manifest['inventory_after_sha256'],'whole_V4_inventory_after_descriptor_only')

metadata=doc(C/'persistent-string-promotion-v4-failure-root-metadata-disposition-v1.json','2bdb3f82886e4c18636a9c2da751b88e1aa78e24dd35dcde7a1e7e76d86eb318','failed_V4_root_metadata')
clarification=doc(C/'persistent-string-promotion-v4-failure-root-metadata-clarification-v1.json','fd6562a9e19394f5da1eafb2ca149e58bf8899bd3a64d484db1a556aeb7f1362','failed_V4_root_count_clarification')
add_map(metadata['checked_files'],'failed_V4_root_metadata_checked_map')
proof_collection=byref(dispositions['proof']['failed_collection'],'failed_V4_actual_tool_collection')
proof_out_path=str(E/'persistent-string-promotion-actual-launch-v4/outer-outcome.json')
proof_start_path=str(E/'persistent-string-promotion-actual-launch-v4/launch-start.json')
proof_out=doc(proof_out_path,metadata['checked_files'][proof_out_path],'failed_V4_actual_outcome')
proof_start=doc(proof_start_path,metadata['checked_files'][proof_start_path],'failed_V4_actual_start')
receipt_refs=[{'path':p,'sha256':h}for p,h in metadata['checked_files'].items()if p.startswith('/workspace/.proof-native/linux-persistent-string-promotion-v4/evidence/')and p.endswith('/receipt.json')]
assert len(receipt_refs)==113
proof_receipts=[byref(v,'failed_V4_command_receipt_metadata')for v in receipt_refs]
proof_receipts_and_refs=sorted(zip(proof_receipts,receipt_refs),key=lambda pair:(pair[0]['started_utc'],pair[1]['path']))
receipt_refs=[value for receipt,value in proof_receipts_and_refs]
proof_controls=[81687,81689,81690,81691,81694]
assert clarification['additional_controls']==proof_controls
proof_job={'session_id':35992,'role':'ordinary_proof_or_audit','collection':dispositions['proof']['failed_collection'],
 'outcome':{'path':proof_out_path,'sha256':metadata['checked_files'][proof_out_path]},
 'launch_start':{'path':proof_start_path,'sha256':metadata['checked_files'][proof_start_path]},
 'collection_schema':proof_collection['schema'],'outcome_schema':proof_out['schema'],'exit_code':1,'receipt_refs':receipt_refs,
 'actual_command_count':113,'all_command_receipts_listed':True,'control_pids':proof_controls,'preservation':root_refs['proof']}


def archive_job(generation,session,code,collection_sha,outcome_sha,start_sha,receipt_path,receipt_sha,controls,preservation):
    directory=E/('persistent-string-promotion-generation4-preservation-actual-'+generation)
    collection_ref={'path':str(directory/'tool-terminal-collection.json'),'sha256':collection_sha}
    outcome_ref={'path':str(directory/'outer-outcome.json'),'sha256':outcome_sha}
    start_ref={'path':str(directory/'launch-start.json'),'sha256':start_sha}
    collection=byref(collection_ref,'archive_'+generation+'_actual_collection')
    outcome=byref(outcome_ref,'archive_'+generation+'_actual_outcome')
    start=byref(start_ref,'archive_'+generation+'_actual_start')
    assert collection['session_id']==session and outcome['outer_exit_code']==code
    assert type(collection['session_id'])is(type(None)if session is None else int)
    receipt_ref={'path':receipt_path,'sha256':receipt_sha}
    assert receipt_ref=={'path':outcome['attempt']+'/receipt.json','sha256':outcome['receipt_sha256']}
    receipt=byref(receipt_ref,'archive_'+generation+'_command_receipt_metadata')
    add_map(receipt['inputs'],'archive_'+generation+'_exact_actual_receipt_inputs')
    if code==0:
        assert set(receipt['outputs'])==set(receipt['expected_outputs']) and len(receipt['outputs'])==4
        add_map(receipt['outputs'],'archive_'+generation+'_actual_success_outputs_descriptor_only')
    recipe_path=str(E/('persistent-string-promotion-generation4-preservation-source-'+generation+'/launch-recipe.json'))
    recipe=doc(recipe_path,archive_roots[generation]['checked_files'][recipe_path],'archive_'+generation+'_reviewed_recipe')
    add_map(recipe['exact_input_sha256'],'archive_'+generation+'_recipe_declared_inputs')
    preflight_path=str(directory/'preflight.json')
    preflight=doc(preflight_path,receipt['inputs'][preflight_path],'archive_'+generation+'_preflight_metadata')
    add_map(preflight['checked_inputs'],'archive_'+generation+'_preflight_checked_map')
    expected={**preflight['checked_inputs'],**recipe['exact_input_sha256'],str(directory/'launch-start.json'):start_sha,
              str(directory/'preflight.json'):receipt['inputs'][preflight_path],str(directory/'group-absence.json'):receipt['inputs'][str(directory/'group-absence.json')]}
    review_path=str(C/('persistent-string-promotion-generation4-preservation-root-source-review-'+generation+'.json'))
    expected[review_path]=start['root_review_sha256'];expected[archive_roots[generation]['launcher']['path']]=archive_roots[generation]['launcher']['sha256']
    assert receipt['inputs']==expected
    assert receipt['command']==outcome['command_argv']==recipe['worker_command_argv']
    assert (code==0)==(receipt['status']=='command_passed_not_proof_accepted')
    assert receipt['leader']['ppid']in controls
    return {'session_id':session,'role':'whole_failed_generation_preservation','collection':collection_ref,'outcome':outcome_ref,'launch_start':start_ref,
     'collection_schema':collection['schema'],'outcome_schema':outcome['schema'],'exit_code':code,'receipt_refs':[receipt_ref],
     'actual_command_count':1,'all_command_receipts_listed':True,'control_pids':controls,'preservation':preservation},receipt


failed_archive,failed_archive_receipt=archive_job('v1',None,1,
 '1efea7e5c82b92f48e41517c40adad3d5dc770402a99db0f8d60d2e770d2fc79','17a5ca2598a4da49aaa235e5506249678fcdefad26d78d4df91c2fd8996405c4','fb8a1bbd6782451152781e74bb5fa7b216cabd91fde28dacd069a93be5d20c14',
 '/workspace/.proof-native/persistent-string-promotion-generation4-preservation-jobs-v1/20261210T224930-4733c095511241528c9d66ccad12284b/receipt.json','7913e021c483272f29a7fd9a73386cf668c54eb3c5105319853a95a861ddebd9',
 [87171,87173,87174,87175],root_refs['archive'])
success_archive,success_receipt=archive_job('v2',46479,0,
 'e508c672af240cdea6ee615ca2a1805f6c177f6df527d7249aaa7455f4099946','ad1a034f4de1a231a28d20f875b6f12eb97007a7e9567925424e74dff3680a08','59e3a90d5a8aeae4a2b8a38dd0780df65180c52654d6d8f7d2cf8d365d53bb7a',
 '/workspace/.proof-native/persistent-string-promotion-generation4-preservation-jobs-v2/20261210T230323-06900059f6ca4b0d9f68c2bada1ae9b5/receipt.json','77097b69ef49a9cdee2c5e3482a298bee7338480bd5ec463bfed614c7a32738e',
 [89259,89261,89262,89263],None)
new_jobs=[proof_job,failed_archive,success_archive]
assert failed_archive['collection']==dispositions['archive']['failed_collection']
for peer in peers.values():assert peer['preservation_collections']==[success_archive['collection']]

accepted_old=doc(E/'persistent-string-promotion-boundary-bindings-v9/preparation-result.json','d3e4a7386f7720d3cf6364558a5a5d69b215256290472f9dbcf0b4d362db849d','accepted_V9_preparation_metadata_for_union')
assert len(accepted_old['leaders'])==236 and accepted_old['required_absent_pids']==old['all_known_control_pids']
leaders=copy.deepcopy(accepted_old['leaders'])+[r['leader']for r in proof_receipts]+[failed_archive_receipt['leader'],success_receipt['leader']]
assert len(leaders)==351 and len({row['pid']for row in leaders})==len({row['pgrp']for row in leaders})==351
for receipt in proof_receipts:assert receipt['leader']['ppid']in proof_controls
controls=sorted(set(old['all_known_control_pids'])|{pid for job in new_jobs for pid in job['control_pids']})
assert len(controls)==33
assert sorted([j['session_id']for j in old['post_disposition_jobs']+new_jobs if j['session_id']is not None])==[35992,46479,72360,87689]
assert len(pins)<=8192 and pins[CANON]==NEW_SOURCE and pins[BEFORE]==OLD_SOURCE
assert all(pins[p]==h for p,h in old['input_refs'].items()if p!=CANON)
for name in ['post-disposition-history.json','root-one-shot-gate.json','preparation-result.json']:
    assert str(E/'persistent-string-promotion-boundary-bindings-v5'/name)not in pins
assert str(H/'boundary-bindings.draft.json')not in pins

# Closure is now explicit. No leaf content is opened by this census.
closure=save('finite-metadata-closure.json',{'schema':'persistent_string_promotion_v5_finite_metadata_selection_closure_v1','pins':dict(sorted(pins.items())),
 'origins':dict(sorted(origins.items())),'sole_historical_redirection_origins':redirects,'input_count':len(pins),
 'all_old_noncanonical_pins_preserved':True,'actual_prepare_executed':False,'payload_read':False,'proof_acceptance':False,'full_port_complete':False})
rows={}
for path in sorted(pins):
    p=Path(path);s=p.lstat()
    assert p.is_absolute()and str(p)==str(p.resolve(strict=True))and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and 0<=s.st_size<=256*2**20,path
    for parent in p.parents:
        mode=parent.lstat().st_mode;assert stat.S_ISDIR(mode)and str(parent)==str(parent.resolve(strict=True))
    rows[path]={k:getattr(s,'st_'+k)for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')}
total=sum(row['size']for row in rows.values());assert total<=2*2**30,total
now=datetime.datetime.now(datetime.timezone.utc).isoformat()
assert datetime.datetime.fromisoformat(now)>=max(datetime.datetime.fromisoformat(d['recorded_utc'])for d in dispositions.values())
binding=copy.deepcopy(old);binding.update(recorded_utc=now,input_refs=dict(sorted(pins.items())),post_disposition_jobs=copy.deepcopy(old['post_disposition_jobs'])+new_jobs,all_known_control_pids=controls)
assert len(binding)==17 and all(binding[k]==old[k]for k in old if k not in ('recorded_utc','input_refs','post_disposition_jobs','all_known_control_pids'))
binding_ref=save('boundary-bindings.draft.json',binding)
census=save('leaf-size-metadata-final.json',{'schema':'persistent_string_promotion_v5_finite_leaf_stat_census_v1','recorded_utc':now,'binding':binding_ref,
 'input_count':len(pins),'total_stat_bytes':total,'file_cap':8192,'leaf_cap':256*2**20,'total_cap':2*2**30,'leaves':rows,
 'explicit_closure_before_stat':closure,'payload_contents_read':False,'current_payload_hashes_verified':False,'proof_acceptance':False,'full_port_complete':False})
metadata_ref=save('verified-metadata-reads.json',{'schema':'persistent_string_promotion_v5_selection_metadata_reads_v1','files':reads,
 'referenced_payload_content_reads':False,'actual_prepare_executed':False,'process_scan_performed':False,'proof_lock_acquired':False,'proof_acceptance':False,'full_port_complete':False})
history=save('history-selection.json',{'schema':'persistent_string_promotion_v5_actual_history_metadata_selection_v1','binding':binding_ref,'jobs':binding['post_disposition_jobs'],
 'leader_count':351,'leaders':leaders,'control_count':33,'control_pids':controls,'post_disposition_sessions':[35992,46479,72360,87689],
 'null_session_retained':True,'current_process_absence_observed':False,'all_receipts_metadata_hashed':True,'proof_acceptance':False,'full_port_complete':False})
summary=save('selection-summary.json',{'schema':'persistent_string_promotion_v5_selection_summary_v1','binding':binding_ref,'finite_closure':closure,
 'stat_census':census,'metadata_reads':metadata_ref,'history_selection':history,'input_count':len(pins),'total_stat_bytes':total,
 'old_input_count':2988,'jobs':5,'new_command_receipts':115,'leaders':351,'controls':33,'actual_prepare_called':False,
 'payload_read':False,'root_and_independent_metadata_review_pending':True,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'binding':binding_ref,'summary':summary,'census':census,'input_count':len(pins),'total_stat_bytes':total,'leaders':351,'controls':33,'payload_read':False},indent=2))
