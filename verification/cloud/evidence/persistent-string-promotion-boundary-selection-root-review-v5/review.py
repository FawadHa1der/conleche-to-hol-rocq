"""Root finite metadata review; actual physical capture remains required."""
import argparse,datetime,hashlib,json
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--peer-path',required=True);p.add_argument('--peer-sha256',required=True);a=p.parse_args()
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-boundary-selection-v5';pins={}
def raw(path,sha):
 path=str(path);b=Path(path).read_bytes();assert hashlib.sha256(b).hexdigest()==sha,path;pins[path]=sha;return b
def doc(path,sha):return json.loads(raw(path,sha))
def byref(v):return doc(v['path'],v['sha256'])
summary=doc(H/'selection-summary-v2.json','fa84cb2a22f67d0a49fcb5b2c434895b0f84108d2334494de76f0f0ae9695308')
freeze=doc(H/'selection-freeze-v3.json','a960c5de066f2e8309b1f4d080b687b0316e76ab9b867004fe49a89fee9816d5')
binding=byref(summary['binding']);closure=byref(summary['finite_closure']);census=byref(summary['stat_census']);history=byref(summary['history_selection']);metadata=byref(summary['metadata_reads'])
assert summary['binding']['sha256']=='6d61028a536f0d37b55debaeea0c9010c6ee31fc03ab6e63940eca89ee80db58'
assert len(binding)==17 and binding['issuer']=='root' and binding['schema']=='persistent_string_promotion_v8_boundary_bindings_v1'
selected=binding['input_refs'];assert len(selected)==4282 and selected==closure['pins']
assert set(census['leaves'])==set(selected) and sum(r['size']for r in census['leaves'].values())==1432216344
assert census['input_count']==4282 and census['total_stat_bytes']==1432216344
for name,value in metadata['files'].items():raw(name,value['sha256'])
old=doc(E/'persistent-string-promotion-boundary-selection-v4/boundary-bindings.draft.json','f77f22a5a8704e08cb94147db6ff266827e0956edeef939d654d55c0e98dd284')
canonical=str(R/'rocq/AguaLArenaPoolCopy0Loop.v');before=str(E/'pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v')
oldsha='5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f';newsha='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6'
assert selected[canonical]==newsha and selected[before]==oldsha and old['input_refs'][canonical]==oldsha
assert all(selected[path]==sha for path,sha in old['input_refs'].items()if path!=canonical)
assert binding['post_disposition_jobs'][:2]==old['post_disposition_jobs'] and len(binding['post_disposition_jobs'])==5
assert all(binding[k]==old[k]for k in old if k not in ('recorded_utc','input_refs','post_disposition_jobs','all_known_control_pids'))
newjobs=binding['post_disposition_jobs'][2:]
assert [j['session_id']for j in newjobs]==[35992,None,46479]
assert [j['actual_command_count']for j in newjobs]==[113,1,1] and [j['exit_code']for j in newjobs]==[1,1,0]
assert newjobs[0]['preservation']['sha256']=='44bb7ca413a9e34cc809935f3fccf20de15be7881c905776f4f79be8a2af1c08'
assert newjobs[1]['preservation']['sha256']=='7000d5d78a4cbd2d2306380502a4b8800ed05d533ca4996e1f3fa58c6cfa6dbc' and newjobs[2]['preservation']is None
expected=doc(E/'persistent-string-promotion-boundary-selection-independent-v5/expected-history.json','92eda529805794a362eec5cff34d6aa9d0919cb636030b04733a4d6377291d5a')
assert binding['all_known_control_pids']==history['control_pids']==expected['expected_all_known_control_pids'] and len(history['leaders'])==351
assert sorted(history['leaders'],key=lambda x:x['pid'])==sorted(expected['expected_leaders'],key=lambda x:x['pid'])
newrefs=[v for j in newjobs for v in j['receipt_refs']]
assert sorted(newrefs,key=lambda x:x['path'])==sorted(expected['expected_new_receipts'],key=lambda x:x['path']) and len(newrefs)==115
assert history['post_disposition_sessions']==[35992,46479,72360,87689]
newreceipts=[byref(ref)for ref in newrefs]
accepted_old=doc(E/'persistent-string-promotion-boundary-bindings-v9/preparation-result.json','d3e4a7386f7720d3cf6364558a5a5d69b215256290472f9dbcf0b4d362db849d')
assert history['leaders']==accepted_old['leaders']+[r['leader']for r in newreceipts]
for name in ('persistent-string-promotion-recovery-root-source-review-v10.json','persistent-string-promotion-boundary-builder-root-source-review-v5.json'):
 path=str(C/name);review=doc(path,selected[path])
 assert datetime.datetime.fromisoformat(review['recorded_utc'])<=datetime.datetime.fromisoformat(binding['recorded_utc'])
 for path,sha in review['checked_files'].items():assert selected[path]==sha,path
plan=doc(C/'persistent-string-promotion-linux-dependencies-v5.json','f405407f508090cecbbdcd94c01c052e663222524cd2d63da95a00592f0132c2')
assert len(plan['modules'])==694
for row in plan['modules'].values():assert selected[str(R/row['path'])]==row['sha256']
peer=doc(a.peer_path,a.peer_sha256)
assert peer['proof_acceptance']is peer['full_port_complete']is False and peer['blocking_findings']==[]
assert peer['metadata_review_passed']is True
assert peer['binding']['path']==summary['binding']['path'] and peer['binding']['sha256']==summary['binding']['sha256']
assert peer['input_count']==4282 and peer['total_stat_bytes']==1432216344
for record in (binding,summary,history,census,closure,metadata,expected):assert record['proof_acceptance']is record['full_port_complete']is False
assert summary['actual_prepare_called']is False and census['current_payload_hashes_verified']is False
pins[str(Path(__file__))]=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
record=dict(schema='persistent_string_promotion_boundary_selection_root_draft_review_v4',issuer='root',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
 status='finite_V5_selection_metadata_reviewed_pending_actual_full_capture',binding={k:summary['binding'][k]for k in ('path','sha256')},
 independent_review={'path':a.peer_path,'sha256':a.peer_sha256},checked_files=dict(sorted(pins.items())),input_count=4282,total_input_bytes_stat_only=1432216344,
 post_disposition_command_jobs=5,new_command_receipts=115,declared_worker_groups=351,declared_control_pids=33,
 all_original_noncanonical_pins_preserved=True,sole_current_source_hash_change='AguaLArenaPoolCopy0Loop',retained_before_source_separate=True,
 complete_declared_source_maps_covered=True,actual_complete_closure_verified=False,all_original_payloads_reread=False,
 actual_full_preparation_accepted=False,gate_issued=False,compiler_launch_authorized=False,proof_acceptance=False,full_port_complete=False)
out=C/'persistent-string-promotion-boundary-selection-root-draft-review-v4.json'
with out.open('x')as stream:json.dump(record,stream,sort_keys=True,indent=2);stream.write('\n')
print(json.dumps({'root_review':{'path':str(out),'sha256':hashlib.sha256(out.read_bytes()).hexdigest()},'metadata_files_checked':len(pins),'full_port_complete':False},sort_keys=True))
