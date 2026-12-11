"""Root metadata review of the additive failed-capture control closure."""
import argparse,datetime,hashlib,json
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--peer-path',required=True);p.add_argument('--peer-sha256',required=True);a=p.parse_args()
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-boundary-selection-v6';checked={}
def raw(path,sha):
 path=str(path);b=Path(path).read_bytes();assert hashlib.sha256(b).hexdigest()==sha,path;checked[path]=sha;return b
def doc(path,sha):return json.loads(raw(path,sha))
def byref(v):return doc(v['path'],v['sha256'])
summary=doc(H/'selection-summary.json','5bf90d0d762581c00a9bca57bf18aa3d9dd43b7d7978498dce86bd11be4846a4')
freeze=doc(H/'selection-freeze.json','9a5f413f8b18d2a367dc132b242cb24940eb27c987f720391f5a67e56844ef92')
for path,sha in freeze['files'].items():raw(path,sha)
binding=byref(summary['binding']);closure=byref(summary['finite_closure']);census=byref(summary['stat_census']);history=byref(summary['history_selection']);metadata=byref(summary['metadata_reads'])
for path,v in metadata['files'].items():raw(path,v['sha256'])
assert summary['binding']['sha256']=='6dda92aceb32de000ba451828f85c5744c78afa5d6139f29a8d7d01ac59617ad'
old=doc(E/'persistent-string-promotion-boundary-selection-v5/boundary-bindings.draft.json','6d61028a536f0d37b55debaeea0c9010c6ee31fc03ab6e63940eca89ee80db58')
pins=binding['input_refs'];assert len(pins)==4406 and len(old['input_refs'])==4282
assert all(pins[p]==h for p,h in old['input_refs'].items()) and len(set(pins)-set(old['input_refs']))==124
assert len(binding)==17 and all(binding[k]==old[k]for k in old if k not in ('recorded_utc','input_refs'))
assert len(binding['post_disposition_jobs'])==5 and len(binding['all_known_control_pids'])==33
assert pins==closure['pins'] and set(census['leaves'])==set(pins)
assert census['input_count']==4406 and census['total_stat_bytes']==sum(v['size']for v in census['leaves'].values())==1447178310
assert len(history['leaders'])==351 and history['control_pids']==binding['all_known_control_pids'] and history['jobs']==binding['post_disposition_jobs']
oldhistory=doc(E/'persistent-string-promotion-boundary-selection-v5/history-selection-v2.json','a5dcbf8fc7d425fdc517a9d797fe1a5263a0ddc581cae078379841e77a3afec4')
assert history['leaders']==oldhistory['leaders'] and history['post_disposition_sessions']==[35992,46479,72360,87689]
for name,sha in [
 ('persistent-string-promotion-boundary-preparation-failure-root-disposition-v2.json','33aa5807ab3a1ad92c9fb84f636f38efd9d4a0a17410ea7d48e860da4f63413f'),
 ('persistent-string-promotion-boundary-preparation-root-source-review-v4.json','fbfd750c4fc44c675dbfe2861b5b15f5c335aa4f10c2316f81978d47b70da0d7'),
 ('persistent-string-promotion-boundary-selection-root-draft-review-v4.json','bdd168974b1d5d421361b13def4c1602d10d88bbf016a2b75c35e56075072559')]:
 path=str(C/name);record=doc(path,sha);assert pins[path]==sha
 assert datetime.datetime.fromisoformat(record['recorded_utc'])<=datetime.datetime.fromisoformat(binding['recorded_utc'])
 for p,h in record['checked_files'].items():assert pins[p]==h,p
failure=doc(C/'persistent-string-promotion-boundary-preparation-failure-root-disposition-v2.json','33aa5807ab3a1ad92c9fb84f636f38efd9d4a0a17410ea7d48e860da4f63413f')
assert failure['actual_tool_session']==43674 and failure['actual_tool_terminal_exit_code']==1 and failure['actual_full_preparation_accepted']is False
assert not any(j['session_id']==43674 for j in binding['post_disposition_jobs'])
collection=byref(failure['collection']);assert collection['session_id']==43674 and collection['tool_result']['chunk_id']=='9132fb' and collection['tool_result']['exit_code']==1
outcome=byref(failure['outcome'])
for value in outcome['files'].values():assert pins[value['path']]==value['sha256']
assert pins[str(E/'persistent-string-promotion-boundary-preparation-root-launch-v5/failure-review-tool-collection.json')]=='3dee6203ca851443a4c920013cbe64408067e676669a12aeff9c3e7ba70db2e8'
for name in ('post-disposition-history.json','preparation-result.json','root-one-shot-gate.json'):assert str(E/'persistent-string-promotion-boundary-bindings-v5'/name)not in pins
peer=doc(a.peer_path,a.peer_sha256);assert peer['metadata_review_passed']is True and peer['blocking_findings']==[]
assert peer['binding']['path']==summary['binding']['path'] and peer['binding']['sha256']==summary['binding']['sha256']
assert peer['input_count']==4406 and peer['total_stat_bytes']==1447178310
for value in (summary,freeze,binding,closure,census,history,metadata,peer):assert value['proof_acceptance']is value['full_port_complete']is False
checked[str(Path(__file__))]=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
record=dict(schema='persistent_string_promotion_boundary_selection_root_draft_review_v5',issuer='root',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
 status='finite_retry_selection_metadata_reviewed_pending_quiescent_physical_capture',binding={k:summary['binding'][k]for k in ('path','sha256')},
 independent_review={'path':a.peer_path,'sha256':a.peer_sha256},checked_files=dict(sorted(checked.items())),input_count=4406,total_input_bytes_stat_only=1447178310,
 all_4282_prior_pins_unchanged=True,added_failed_capture_controls=124,ordinary_history_unchanged=True,post_disposition_command_jobs=5,declared_worker_groups=351,declared_control_pids=33,
 all_writers_must_be_quiescent_during_physical_capture=True,actual_complete_closure_verified=False,all_original_payloads_reread=False,actual_full_preparation_accepted=False,
 gate_issued=False,compiler_launch_authorized=False,proof_acceptance=False,full_port_complete=False)
out=C/'persistent-string-promotion-boundary-selection-root-draft-review-v5.json'
with out.open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'root_review':{'path':str(out),'sha256':hashlib.sha256(out.read_bytes()).hexdigest()},'checked_metadata_files':len(checked),'full_port_complete':False},sort_keys=True))
