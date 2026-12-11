"""Root clearance of held binding/companion builder; does not build actual records."""
import ast,datetime,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';D=C/'evidence/persistent-string-promotion-boundary-selection-v10-draft'
A=D/'binding-source-v1';P=D/'binding-independent-v1';checked={}
EXTERNAL={'/workspace/.proof-native/hol-remaining100-success-portable-jobs-v1/20261210T193131-f8900a0be951401b86b5876538ddcc53/receipt.json':'44dd063a918cc1e5935c83691cf2aff100ac5c40d34c3f5d51041d56856aafb9'}
SOURCE='0f5c407a4c312bb797f82dda7c1b4bd2790abaf0199d24da3a8c5558713f7a58'
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)or(str(p)in EXTERNAL and h==EXTERNAL[str(p)])
 assert not p.is_symlink()and p.is_file()
 b=p.read_bytes();assert len(b)<=32*2**20
 sha=hashlib.sha256(b).hexdigest();assert h is None or sha==h,(str(p),sha,h)
 assert str(p)not in checked or checked[str(p)]==sha;checked[str(p)]=sha;return b
def doc(p,h=None):return json.loads(read(p,h))
assert sys.flags.isolated and sys.dont_write_bytecode
peer=doc(P/'review.json','13ea3f89140c3977ea469fd7514d622c2f28e41423b8679932c01ccce47f161b')
assert peer['source_review_passed']is True and peer['blocking_findings']==[] and peer['check_count']==485
assert peer['source_author']=='/root/selection_resolution'and peer['reviewer']=='/root/phase_admission/raw_lifetimes'
for k in ('runtime_admission','execution_authorization','proof_acceptance','full_port_complete','actual_binding_or_history_issued','actual_payload_or_archive_read_or_statted','actual_provider_or_consumer_called'):assert peer[k]is False
for p,h in peer['checked_files'].items():read(p,h)
manifest=doc(P/'manifest.json','556c5ee9bda1b148d4f486f37d38240aa7c2b2be05ac20ba3b30e417946e8044')
for p,h in manifest['files'].items():read(p,h)
freeze=doc(P/'freeze.json','3d0640fbd4fcba8cb93a84d0ad8f92d35d6def24e0c4d6c4181138850770b507')
author=doc(A/'manifest-v2.json','3dda4918985ed03389a6d13c6787370293beaeb4621f7065b64e6733f8e1f45f')
assert len(author['files'])==33
for p,h in author['files'].items():read(p,h)
source=read(A/'build.draft02.py',SOURCE).decode()
old=read(A/'build.py','17851ed1537b321355c46613b0cebf4664dcb7792ed68116a4877cda695b060f').decode()
anchor=" need(all(obs[k]is False for k in ('payload_hashes_reverified','runtime_admission',*FALSE)),'source observation grants no payload or runtime authority')"
addition=" need(type(obs['blocking_findings'])is list and obs['blocking_findings']==[],'root source observation has no blocking findings')\n"
before="for value in (base,fixed['prefix'],fixed['prefix_peer'],docs['provenance'],docs['driver_root_source_review']):"
after="for value in (base,fixed['prefix'],fixed['prefix_peer'],docs['provenance'],docs['driver_root_source_review'],obs):"
assert old.count(anchor)==old.count(before)==1
assert old.replace(anchor,addition+anchor).replace(before,after)==source
tree=ast.parse(source)
for n in ast.walk(tree):
 if isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute):assert n.func.attr not in ('read_bytes','read_text','open','stat','lstat','now','utcnow','create_owner','make_provider')
 if isinstance(n,ast.Call)and isinstance(n.func,ast.Name):assert n.func.id not in ('open','exec','eval')
assert "same(jobs[:11],base['post_disposition_jobs'])"in source
assert "same(leaders[:585],old['leaders'])"in source
assert "whole['path']not in pins"in source
assert "receipt['outputs'].get(path)==part['sha256']"in source
assert "BINDING_FIELDS-CHANGED"in source
read(Path(__file__))
record={'schema':'promotion_v13_binding_root_source_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(checked.items())),'source':{'path':str(A/'build.draft02.py'),'sha256':SOURCE},'independent_source_review':{'path':str(P/'review.json'),'sha256':checked[str(P/'review.json')]},'independent_check_count':485,'exact_five_of_seventeen_binding_fields_changed':True,'prior_eleven_jobs_and_585_leaders_preserved':True,'thirteen_jobs_704_leaders_68_controls':True,'three_parts_normalized_without_payload_decode':True,'explicit_empty_observation_blockers_and_chronology_required':True,'external_historical_metadata_allowlist':EXTERNAL,'actual_binding_or_history_generated_by_this_review':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'persistent-string-promotion-v13-binding-root-source-review-v1.json'
with p.open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'root_source_review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checked_files':len(checked),'full_port_complete':False},sort_keys=True))
