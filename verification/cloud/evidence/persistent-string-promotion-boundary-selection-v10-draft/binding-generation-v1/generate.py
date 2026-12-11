"""Generate reviewed source-only binding drafts; no consumer, history or request issuance."""
import datetime,hashlib,json,os,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
D=E/'persistent-string-promotion-boundary-selection-v10-draft';O=Path(__file__).parent
SOURCE={'path':str(D/'binding-source-v1/build.draft02.py'),'sha256':'0f5c407a4c312bb797f82dda7c1b4bd2790abaf0199d24da3a8c5558713f7a58'}
ROOT={'path':str(C/'persistent-string-promotion-v13-binding-root-source-review-v1.json'),'sha256':'727b2b6d86737795cda0e94d8a8d0fe270ef1ec35220daa993c131d9f756a994'}
PEER={'path':str(D/'binding-independent-v1/review.json'),'sha256':'13ea3f89140c3977ea469fd7514d622c2f28e41423b8679932c01ccce47f161b'}
OBS={'path':str(C/'persistent-string-promotion-v13-initial-selection-root-source-observation-v1.json'),'sha256':'66f06d30745297cb98a37c43d60b842473e04daa9e435e79f71aebe197c0e2d1'}
EXTERNAL={'/workspace/.proof-native/hol-remaining100-success-portable-jobs-v1/20261210T193131-f8900a0be951401b86b5876538ddcc53/receipt.json':'44dd063a918cc1e5935c83691cf2aff100ac5c40d34c3f5d51041d56856aafb9'}
buffers={};checked={}
def raw(ref):
 assert type(ref)is dict and set(ref)=={'path','sha256'}
 p=Path(ref['path']);h=ref['sha256'];assert p.is_relative_to(C)or(str(p)in EXTERNAL and h==EXTERNAL[str(p)])
 assert not p.is_symlink()and p.is_file();b=p.read_bytes()
 assert len(b)<=32*2**20 and hashlib.sha256(b).hexdigest()==h
 assert str(p)not in checked or checked[str(p)]==h
 buffers[str(p)]=b;checked[str(p)]=h;assert sum(map(len,buffers.values()))<=128*2**20
 return b
def doc(ref):return json.loads(raw(ref))
def encode(d):return(json.dumps(d,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def save(p,b):
 with p.open('xb')as f:f.write(b);f.flush();os.fsync(f.fileno())
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
assert sys.flags.isolated and sys.dont_write_bytecode
for p in (D/'boundary-bindings.draft.json',D/'history-selection.json',O/'parameters.json',O/'pure-conservation.json',O/'source-generation.json'):
 assert not p.exists()and not p.is_symlink(),p
root=doc(ROOT);peer=doc(PEER)
assert root['issuer']=='root'and root['source_review_passed']is True and root['blocking_findings']==[]
assert root['source']==SOURCE and root['independent_source_review']==PEER
assert peer['source']==SOURCE and peer['source_review_passed']is True and peer['blocking_findings']==[]
for review in (root,peer):
 assert review['checked_files'][SOURCE['path']]==SOURCE['sha256']
 assert review['execution_authorization']is review['proof_acceptance']is review['full_port_complete']is False
namespace={'__name__':'_root_exact_held_binding_builder','__file__':SOURCE['path']}
exec(compile(raw(SOURCE),SOURCE['path'],'exec',dont_inherit=True,optimize=0),namespace)
for ref in namespace['FIXED'].values():raw(ref)
observation=doc(OBS)
for key in ('provenance','configuration','declaration','stat_census','driver_root_source_review','independent_source_review'):raw(observation[key])
config=doc(observation['configuration'])
for key in ('combined_source_root','combined_source_peer','materializer_root','materializer_peer'):raw(config['known_source_anchors'][key])
stamp=datetime.datetime.now(datetime.timezone.utc).isoformat()
parameters={'schema':'promotion_v13_held_binding_parameters_v1','source_observation':OBS,'recorded_utc':stamp,'root_confirms_complete_serial_history':True,'prefix':namespace['FIXED']['prefix'],'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
binding,companion,conservation=namespace['build_records'](parameters,buffers)
assert conservation['input_count']==15714 and conservation['physical_bytes_stat_only']==1879111469
assert conservation['jobs']==13 and conservation['leaders']==704 and conservation['controls']==68
assert conservation['archive_representation_mode']=='parts'
assert conservation['root_history_issued']is conservation['runtime_admission']is False
refs={'parameters':save(O/'parameters.json',encode(parameters)),'binding':save(D/'boundary-bindings.draft.json',binding),'history_selection':save(D/'history-selection.json',companion),'pure_conservation':save(O/'pure-conservation.json',encode(conservation))}
assert {k:refs['binding'][k]for k in ('path','sha256')}==conservation['binding']
assert {k:refs['history_selection'][k]for k in ('path','sha256')}==conservation['history_selection']
self_ref={'path':str(Path(__file__)),'sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
record={'schema':'promotion_v13_root_source_binding_generation_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source':SOURCE,'source_root_review':ROOT,'source_peer_review':PEER,'root_source_observation':OBS,'generator':self_ref,'outputs':refs,'checked_source_metadata':dict(sorted(checked.items())),'source_metadata_buffer_bytes':sum(map(len,buffers.values())),'source_draft_binding_and_companion_written':True,'root_complete_prefix_assertion_scope':'These exact13 completed ordinary jobs are the unchanged serial boundary for this task. Subsequent work has been source/metadata/stat work only; no new ordinary compiler, kernel, archive or provider job is asserted. This does not observe current process absence.','pure_conservation_record_describes_in_memory_builder_only':True,'initial_input_count':15714,'physical_bytes_stat_only':1879111469,'jobs':13,'leaders':704,'controls':68,'archive_representation_mode':'parts','actual_operational_prepared_history_written':False,'actual_materializer_or_provider_executed':False,'current_payload_hashes_verified':False,'current_process_absence_observed':False,'root_history_issued':False,'complete_final_phase_budget_admitted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
generation=save(O/'source-generation.json',encode(record))
print(json.dumps({'source_generation':generation,'binding':refs['binding'],'history_selection':refs['history_selection'],'input_count':15714,'physical_bytes_stat_only':1879111469,'runtime_admission':False,'full_port_complete':False},sort_keys=True))
