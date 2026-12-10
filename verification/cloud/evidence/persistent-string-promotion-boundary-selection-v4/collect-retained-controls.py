"""Stage exact authorized retained metadata for V9 selection; no payload access or preparation."""
import datetime,hashlib,json,stat
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');E=C/'evidence';H=E/'persistent-string-promotion-boundary-selection-v4'
OLD=E/'persistent-string-promotion-boundary-selection-v3/boundary-bindings.draft.json';OLD_SHA='da391aa7efbc0951cfa1f022ed60fa5fda9884b92cf782917e6b97352a5e3655'
ROOT_ACCEPT=C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v1.json';ACCEPT_SHA='dc76e7eabb2e5d3db4bfa6b3785992f388366ebdb96f297dd9fbfb4031a53e80'
ROOT_NEG=C/'persistent-string-promotion-recovery-root-dispatch-source-rejection-v8.json';NEG_SHA='8a135b1c108688b2c75806ee728f86b84c3c917cf5e4b8f6293345265e2bbc9e'
PEER_NEG=C/'persistent-string-promotion-recovery-outer-alias-independent-source-review-v1.json';PEER_SHA='d32649610eb08e6b6f150090335562cb50a7c77a63a7d1816fd630b38f140e4a'
LAUNCH=E/'persistent-string-promotion-boundary-preparation-root-launch-v2';read_metadata={}
def stat_leaf(p):
 assert p.is_absolute()and p.resolve(strict=True)==p;s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1 and 0<=s.st_size<=256*2**20
 for a in p.parents:
  s2=a.lstat();assert stat.S_ISDIR(s2.st_mode)and a.resolve(strict=True)==a
 return {k:getattr(s,'st_'+k)for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')}
def read(p,d=None):
 s=stat_leaf(p);assert s['size']<=64*2**20;b=p.read_bytes();assert stat_leaf(p)==s;observed=hashlib.sha256(b).hexdigest()
 if d is not None:assert observed==d
 read_metadata[str(p)]={'sha256':observed,'size':len(b)};return b,observed
old=json.loads(read(OLD,OLD_SHA)[0]);accepted=json.loads(read(ROOT_ACCEPT,ACCEPT_SHA)[0]);rejected=json.loads(read(ROOT_NEG,NEG_SHA)[0]);peer=json.loads(read(PEER_NEG,PEER_SHA)[0])
assert len(old)==17 and len(old['input_refs'])==2833 and len(old['post_disposition_jobs'])==2
assert accepted['actual_full_preparation_accepted']is True and accepted['ordinary_proof_or_audit_command_job_created']is False and len(accepted['checked_files'])==24
assert rejected['source_review_passed']is False and len(rejected['checked_files'])==10 and peer['source_dispatch_ready']is False and len(peer['checked_files'])==9
controls={};origins={}
def add(p,d,origin):
 if p in controls and controls[p]is not None and d is not None:assert controls[p]==d
 if p not in controls or controls[p]is None:controls[p]=d
 origins.setdefault(p,[]).append(origin)
for p,d,label,o in [(ROOT_ACCEPT,ACCEPT_SHA,'accepted_capture77953',accepted),(ROOT_NEG,NEG_SHA,'root_v8_dispatch_rejection',rejected),(PEER_NEG,PEER_SHA,'independent_v8_dispatch_rejection',peer)]:
 add(str(p),d,label+'_record')
 for q,h in o['checked_files'].items():add(q,h,label+'_declared_map')
direct=sorted(LAUNCH.iterdir());assert len(direct)==9
for p in direct:assert p.is_file()and not p.is_symlink();add(str(p),None,'accepted_capture77953_root_launch_direct_file')
# All prospective leaf metadata is checked before hashing selected control contents.
prospective=set(old['input_refs'])|set(controls);rows={p:stat_leaf(Path(p))for p in sorted(prospective)}
assert len(rows)<=8192 and sum(r['size']for r in rows.values())<=2*2**30
for p,d in list(controls.items()):controls[p]=read(Path(p),d)[1]
pins=dict(old['input_refs']);added={}
for p,d in controls.items():
 if p in pins:assert pins[p]==d
 else:pins[p]=d;added[p]=d
assert all(stat_leaf(Path(p))==s for p,s in rows.items())
r={'schema':'persistent_string_promotion_v9_retained_control_selection_stage_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'original_binding':{'path':str(OLD),'sha256':OLD_SHA},'accepted_capture':{'path':str(ROOT_ACCEPT),'sha256':ACCEPT_SHA},'root_rejection':{'path':str(ROOT_NEG),'sha256':NEG_SHA},'peer_rejection':{'path':str(PEER_NEG),'sha256':PEER_SHA},'authorized_control_count':len(controls),'control_pins':dict(sorted(controls.items())),'control_origins':dict(sorted(origins.items())),'root_launch_direct_files':[str(p)for p in direct],'added_control_count':len(added),'added_pins':dict(sorted(added.items())),'provisional_input_count':len(pins),'provisional_total_stat_bytes':sum(x['size']for x in rows.values()),'provisional_input_refs':dict(sorted(pins.items())),'stat_leaves':rows,'verified_metadata_reads':read_metadata,'new_source_closure_pending':True,'binding_frozen':False,'expected_binding_schema':'persistent_string_promotion_v8_boundary_bindings_v1','expected_preparation_schema':'persistent_string_promotion_v8_boundary_preparation_v1','expected_history_schema':'persistent_string_promotion_post_disposition_history_v7','planned_history_path':str(E/'persistent-string-promotion-boundary-bindings-v9/post-disposition-history.json'),'planned_result_path':str(E/'persistent-string-promotion-boundary-bindings-v9/preparation-result.json'),'old_v8_history_and_result_retained':True,'ordinary_history_jobs_added':False,'post_disposition_job_count':2,'recursive_older_control_maps_followed':False,'payload_read':False,'actual_prepare_called':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'retained-control-stage-v1.json';p.open('x').write(json.dumps(r,sort_keys=True,indent=2)+'\n');print(json.dumps({'stage_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'authorized_controls':len(controls),'new_controls':len(added),'provisional_inputs':len(pins),'provisional_stat_bytes':r['provisional_total_stat_bytes'],'new_source_closure_pending':True}))
