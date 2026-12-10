"""Additive metadata closure only. No payload hashing, validators or preparation."""
import ast,copy,datetime,hashlib,json,stat
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');E=C/'evidence';H=E/'persistent-string-promotion-boundary-selection-v3'
OLD=E/'persistent-string-promotion-boundary-selection-v2/attempt01/boundary-bindings.draft.json';OLD_SHA='4b3d9b5975b47d3fd8fbdeda3875a2437f2a0de7cefe9fda94e4ce1c695d58a3'
FAIL=C/'persistent-string-promotion-boundary-preparation-failure-root-disposition-v1.json';FAIL_SHA='bfedf2af899c9d79dc4b191d7ef55a047ada027b71b98bf22caa7702b39130b4'
LAUNCH=E/'persistent-string-promotion-boundary-preparation-root-launch-v1'
MISSING='/workspace/.proof-native/cloud-bootstrap/native-conagua-default-v1.log';MISSING_SHA='4282e5a9a14bae16a149c4e009dbcca104eb6570e368908a25d7a920be683cec'
ORIGIN=E/'hol-remaining100-actual-launch-v6/preflight.json';ORIGIN_SHA='ea24ca6d14d4c99c2b90da4b39700a5bf1ae6d9950996e4c28394bca976dd013'
metadata_reads={}
def snapshot(p):
    assert p.is_absolute() and str(p)==str(p.resolve(strict=True));s=p.lstat()
    assert stat.S_ISREG(s.st_mode)and s.st_nlink==1 and 0<=s.st_size<=256*2**20
    for a in p.parents:
        q=a.lstat();assert stat.S_ISDIR(q.st_mode)and a.resolve(strict=True)==a
    return {k:getattr(s,'st_'+k)for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')}
def read_metadata(p,d=None):
    p=Path(p);s=snapshot(p);assert s['size']<=64*2**20
    b=p.read_bytes();assert snapshot(p)==s
    observed=hashlib.sha256(b).hexdigest()
    if d is not None:assert observed==d
    metadata_reads[str(p)]={'sha256':observed,'size':len(b)}
    return b,observed

def doc(p,d):return json.loads(read_metadata(p,d)[0])
def write(name,value):
    p=H/name;b=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();p.open('xb').write(b);return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
old=doc(OLD,OLD_SHA);failure=doc(FAIL,FAIL_SHA);origin=doc(ORIGIN,ORIGIN_SHA)
assert origin['checked_inputs'][MISSING]==MISSING_SHA
assert failure['missing_input']==MISSING and failure['ordinary_proof_or_audit_command_job_created']is False and failure['full_preparation_returned']is False
assert len(failure['checked_files'])==19
assert len(old)==17 and len(old['input_refs'])==2808 and len(old['post_disposition_jobs'])==2
census=doc(H/'v6-implicit-callsite-census.json','64779d20456a42edc379f928076cc5a9d6144dcb23257d333c48b07d0bdcc3ec')
assert [r['path']for r in census['missing_leaf_descriptors']]==[MISSING]
# Freeze exact declared19 plus every directly authorized existing launcher file. No recursive map traversal.
controls={str(FAIL):FAIL_SHA,**failure['checked_files']};direct=sorted(LAUNCH.iterdir());assert len(direct)==9
for p in direct:
    assert p.is_file()and not p.is_symlink();controls.setdefault(str(p),None)
# Preflight the entire prospective physical domain before hashing any newly selected control content.
prospective=set(old['input_refs'])|set(controls)|{MISSING};assert len(prospective)<=8192
rows={p:snapshot(Path(p))for p in sorted(prospective)};total=sum(r['size']for r in rows.values());assert total<=2*2**30
for p,d in list(controls.items()):
    _,observed=read_metadata(p,d);controls[p]=observed
pins=dict(old['input_refs']);additions={}
for p,d in {**controls,MISSING:MISSING_SHA}.items():
    if p in pins:assert pins[p]==d
    else:additions[p]=d;pins[p]=d
assert set(pins)==prospective and all(snapshot(Path(p))==r for p,r in rows.items())
# Only declared old pins plus the fixed missing leaf and explicitly authorized failure controls.
new=copy.deepcopy(old);new['input_refs']=dict(sorted(pins.items()));new['recorded_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat()
assert all(new[k]==old[k]for k in old if k not in ('input_refs','recorded_utc'))
assert len(new)==17 and len(new['post_disposition_jobs'])==2
stat_ref=write('leaf-size-metadata-v1.json',{'schema':'persistent_string_promotion_corrected_binding_stat_census_v1','recorded_utc':new['recorded_utc'],'input_count':len(pins),'total_stat_bytes':total,'leaf_cap':256*2**20,'total_cap':2*2**30,'count_cap':8192,'at_or_above_leaf_cap':[p for p,r in rows.items()if r['size']>=256*2**20],'remaining_total_margin':2*2**30-total,'leaves':rows,'payload_bytes_read':False,'physical_input_hashes_reobserved':False,'proof_acceptance':False,'full_port_complete':False})
binding_ref=write('boundary-bindings.draft.json',new)
closure_ref=write('failure-control-closure.json',{'schema':'persistent_string_promotion_failed_preparation_control_closure_v1','root_disposition':{'path':str(FAIL),'sha256':FAIL_SHA},'root_checked_file_count':19,'direct_authorized_directory':str(LAUNCH),'direct_file_count':len(direct),'direct_files':[str(p)for p in direct],'control_count':len(controls),'controls':dict(sorted(controls.items())),'recursive_older_checked_files_followed':False,'ordinary_proof_or_audit_job_added':False,'post_disposition_job_count':2,'proof_acceptance':False,'full_port_complete':False})
read_ref=write('verified-metadata-reads.json',{'schema':'persistent_string_promotion_corrected_binding_metadata_reads_v1','files':metadata_reads,'metadata_leaf_limit_bytes':64*2**20,'new_payload_log_read':False,'proof_acceptance':False,'full_port_complete':False})
summary={'schema':'persistent_string_promotion_corrected_finite_binding_draft_v1','recorded_utc':new['recorded_utc'],'original_binding':{'path':str(OLD),'sha256':OLD_SHA},'successor_binding':binding_ref,'changed_binding_fields':['input_refs','recorded_utc'],'schema_field_count':17,'new_input_count':len(pins),'new_total_stat_bytes':total,'old_input_count':2808,'old_total_stat_bytes':1321351301,'added_input_count':len(additions),'added_stat_bytes':sum(rows[p]['size']for p in additions),'added_pins':dict(sorted(additions.items())),'implicit_missing_count':1,'implicit_missing_leaf':{'path':MISSING,'sha256':MISSING_SHA,'size':rows[MISSING]['size'],'historical_origin':{'path':str(ORIGIN),'sha256':ORIGIN_SHA,'key':'checked_inputs'},'current_payload_hash_observed':False},'implicit_callsite_census':{'path':str(H/'v6-implicit-callsite-census.json'),'sha256':'64779d20456a42edc379f928076cc5a9d6144dcb23257d333c48b07d0bdcc3ec'},'failure_control_closure':closure_ref,'size_census':stat_ref,'metadata_reads':read_ref,'post_disposition_jobs_unchanged':True,'post_disposition_job_count':2,'known_control_pids_unchanged':True,'caps_unchanged':True,'new_capture_source_controls_in_own_binding':False,'new_binding_self_in_own_map':False,'actual_payload_read':False,'actual_prepare_called':False,'actual_closure_acceptance_unproven':True,'proof_acceptance':False,'full_port_complete':False}
summary_ref=write('capsule-draft.json',summary)
print(json.dumps({'binding':binding_ref,'capsule':summary_ref,'failure_controls':closure_ref,'stat_census':stat_ref,'input_count':len(pins),'total_stat_bytes':total,'added_count':len(additions),'added_bytes':sum(rows[p]['size']for p in additions),'implicit_missing_count':1,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
