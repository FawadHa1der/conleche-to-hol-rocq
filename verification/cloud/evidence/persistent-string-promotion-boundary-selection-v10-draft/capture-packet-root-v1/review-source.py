"""Root clearance of held six-file capture source composition; no runtime calls."""
import ast,datetime,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';D=C/'evidence/persistent-string-promotion-boundary-selection-v10-draft'
A=D/'capture-packet-source-v1';P=D/'capture-packet-independent-v1';checked={}
EXTERNAL={'/workspace/.proof-native/hol-remaining100-success-portable-jobs-v1/20261210T193131-f8900a0be951401b86b5876538ddcc53/receipt.json':'44dd063a918cc1e5935c83691cf2aff100ac5c40d34c3f5d51041d56856aafb9'}
SOURCE='39fba8d1d8358ec4d28ea47c0f87941eb549a281ca401d2d36d3683b7ebcc6c9'
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)or(str(p)in EXTERNAL and h==EXTERNAL[str(p)])
 assert not p.is_symlink()and p.is_file()
 b=p.read_bytes();assert len(b)<=32*2**20
 sha=hashlib.sha256(b).hexdigest();assert h is None or sha==h,(str(p),sha,h)
 assert str(p)not in checked or checked[str(p)]==sha;checked[str(p)]=sha;return b
def doc(p,h=None):return json.loads(read(p,h))
assert sys.flags.isolated and sys.dont_write_bytecode
peer=doc(P/'review.json','bd99777411fe389c0d6d696591572bebb5cc6ed542f1fb8e4e9bb732cef7a2ef')
assert peer['source_review_passed']is True and peer['blocking_findings']==[]and peer['check_count']==397
for k in ('execution_authorization','proof_acceptance','full_port_complete'):assert peer[k]is False
for p,h in peer['checked_files'].items():read(p,h)
manifest=doc(P/'manifest.json','2615a283128293cec3c133f59e81b3789a816a79821dfda0b005f744cbe73fd8');assert len(manifest['files'])==55
for p,h in manifest['files'].items():read(p,h)
doc(P/'freeze.json','9b347d4261afd9c71fed339f5a4500efd70b512bc2afa1eba84e94c6a9e62e90')
source=read(A/'build.py',SOURCE).decode();tree=ast.parse(source)
for n in ast.walk(tree):
 if isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute):assert n.func.attr not in ('read_bytes','read_text','open','stat','lstat','now','utcnow','create_owner','make_provider')
 if isinstance(n,ast.Call)and isinstance(n.func,ast.Name):assert n.func.id not in ('open','main','prepare','materialize','build_records')
 if isinstance(n,ast.Call)and isinstance(n.func,ast.Subscript)and isinstance(n.func.slice,ast.Constant):assert n.func.slice.value not in ('build_records','main','prepare','materialize')
assert "downstream['build_role']('capture'"in source and "core2['build_consumer']('preparation'"in source
assert "len(files)==6"in source
assert "request['issued_utc']is None and request['runner_root_source_review']['sha256']is None"in source
assert "len(terminal['collection_fields'])==11"in source and "len(acceptance['exact_fields'])==24"in source
assert "scope['utc'](binder_root['recorded_utc'])<=stamp"in source
assert "same(binding,expected)"in source and "pins.get(implementation['path'])==implementation['sha256']"in source
read(Path(__file__))
record={'schema':'promotion_v13_capture_packet_root_source_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(checked.items())),'source':{'path':str(A/'build.py'),'sha256':SOURCE},'independent_source_review':{'path':str(P/'review.json'),'sha256':checked[str(P/'review.json')]},'independent_check_count':397,'exact_six_file_pure_composition':True,'uses_reviewed_downstream_and_core_metadata_transformers':True,'preserves_null_late_review_hash_and_issuance_fields':True,'preserves_loader_full11_and_exact24_acceptance_contract':True,'exact_binding_and_companion_validated_without_generation':True,'external_historical_metadata_allowlist':EXTERNAL,'production_packet_generated_by_this_review':False,'actual_control_or_consumer_invoked':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'persistent-string-promotion-v13-capture-packet-root-source-review-v1.json'
with p.open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'root_source_review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checked_files':len(checked),'full_port_complete':False},sort_keys=True))
