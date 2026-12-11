"""Generate six reviewed source/control drafts only; no runtime consumer call."""
import datetime,hashlib,json,os,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
D=E/'persistent-string-promotion-boundary-selection-v10-draft';O=Path(__file__).parent
SOURCE={'path':str(D/'capture-packet-source-v1/build.py'),'sha256':'39fba8d1d8358ec4d28ea47c0f87941eb549a281ca401d2d36d3683b7ebcc6c9'}
ROOT={'path':str(C/'persistent-string-promotion-v13-capture-packet-root-source-review-v1.json'),'sha256':'1537ec1adf2313ee2dab5e2d00a5ef6ee92c5eea3bf25ac9d724a6cd6b7c9c97'}
PEER={'path':str(D/'capture-packet-independent-v1/review.json'),'sha256':'bd99777411fe389c0d6d696591572bebb5cc6ed542f1fb8e4e9bb732cef7a2ef'}
PARAMETERS={'schema':'promotion_v13_held_capture_packet_parameters_v1',
 'source_observation':{'path':str(C/'persistent-string-promotion-v13-initial-selection-root-source-observation-v1.json'),'sha256':'66f06d30745297cb98a37c43d60b842473e04daa9e435e79f71aebe197c0e2d1'},
 'binding':{'path':str(D/'boundary-bindings.draft.json'),'sha256':'7c89eb72c6d14d871fa3756b2d83594adf2ba1f0fa33ee58b042acfafe47721f'},
 'selected_history':{'path':str(D/'history-selection.json'),'sha256':'43c0b071fc38fae02af18a60c8647ccf8656876e731bab831b46bc3a2e6dfbbc'},
 'binding_builder_root_review':{'path':str(C/'persistent-string-promotion-v13-binding-root-source-review-v1.json'),'sha256':'727b2b6d86737795cda0e94d8a8d0fe270ef1ec35220daa993c131d9f756a994'},
 'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
EXTERNAL={'/workspace/.proof-native/hol-remaining100-success-portable-jobs-v1/20261210T193131-f8900a0be951401b86b5876538ddcc53/receipt.json':'44dd063a918cc1e5935c83691cf2aff100ac5c40d34c3f5d51041d56856aafb9'}
buffers={};checked={}
def raw(ref):
 assert type(ref)is dict and set(ref)=={'path','sha256'}
 p=Path(ref['path']);h=ref['sha256'];assert p.is_relative_to(C)or(str(p)in EXTERNAL and h==EXTERNAL[str(p)])
 assert p.is_file()and not p.is_symlink();b=p.read_bytes();assert len(b)<=32*2**20 and hashlib.sha256(b).hexdigest()==h
 assert str(p)not in checked or checked[str(p)]==h;buffers[str(p)]=b;checked[str(p)]=h
 assert sum(map(len,buffers.values()))<=128*2**20;return b
def doc(ref):return json.loads(raw(ref))
def load(ref):
 n={'__name__':'_root_pinned_inert_source_composition','__file__':ref['path']}
 exec(compile(raw(ref),ref['path'],'exec',dont_inherit=True,optimize=0),n);return n
def encode(d):return(json.dumps(d,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def save(p,b):
 with p.open('xb')as f:f.write(b);f.flush();os.fsync(f.fileno())
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
assert sys.flags.isolated and sys.dont_write_bytecode
root=doc(ROOT);peer=doc(PEER)
assert root['issuer']=='root'and root['source_review_passed']is True and root['blocking_findings']==[]and root['source']==SOURCE and root['independent_source_review']==PEER
assert peer['source_review_passed']is True and peer['blocking_findings']==[]
for record in (root,peer):assert record['checked_files'][SOURCE['path']]==SOURCE['sha256']and record['execution_authorization']is record['proof_acceptance']is record['full_port_complete']is False
m=load(SOURCE)
for ref in m['FIXED'].values():raw(ref)
for ref in m['BASELINES'].values():raw(ref)
binder=load(m['FIXED']['binder'])
for ref in binder['FIXED'].values():raw(ref)
for k in ('source_observation','binding','selected_history','binding_builder_root_review'):raw(PARAMETERS[k])
obs=doc(PARAMETERS['source_observation'])
for k in ('provenance','configuration','declaration','stat_census','driver_root_source_review','independent_source_review'):raw(obs[k])
known=doc(m['FIXED']['known_parameters'])
for ref in known['dependencies'].values():
 if ref is not None:raw(ref)
files,conservation=m['build_packet'](PARAMETERS,buffers)
capture=E/'persistent-string-promotion-boundary-preparation-source-v9'
expected={str(capture/name)for name in ('prepare.py','command-template.json','root-request-template.json','terminal-collection-contract.json','acceptance/confirm-preparation.candidate.py')}|{str(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v10.json')}
assert set(files)==expected and len(files)==6
for p in [*(Path(p)for p in files),O/'parameters.json',O/'pure-conservation.json',O/'source-generation.json']:
 assert not p.exists()and not p.is_symlink(),p
assert conservation['late_runner_review_sha_and_issued_time_still_null']is True and conservation['full11_terminal_contract_preserved']is True
capture.mkdir(exist_ok=False);(capture/'acceptance').mkdir(exist_ok=False)
outputs={p:save(Path(p),b)for p,b in sorted(files.items())}
params=save(O/'parameters.json',encode(PARAMETERS));pure=save(O/'pure-conservation.json',encode(conservation))
for p,r in outputs.items():assert r['sha256']==conservation['files'][p]['sha256']
record={'schema':'promotion_v13_root_capture_packet_source_generation_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source':SOURCE,'root_source_review':ROOT,'independent_source_review':PEER,'parameters':params,'pure_conservation':pure,'outputs':outputs,'generator':{'path':str(Path(__file__)),'sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()},'checked_source_metadata':dict(sorted(checked.items())),'source_metadata_buffer_bytes':sum(map(len,buffers.values())),'six_source_and_inert_template_files_written':True,'pure_conservation_record_describes_in_memory_builder_only':True,'late_root_review_hash_and_issuance_still_null':True,'operational_request_or_acceptance_issued':False,'preparation_or_provider_or_runtime_main_called':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
generation=save(O/'source-generation.json',encode(record))
print(json.dumps({'source_generation':generation,'outputs':outputs,'runtime_admission':False,'full_port_complete':False},sort_keys=True))
