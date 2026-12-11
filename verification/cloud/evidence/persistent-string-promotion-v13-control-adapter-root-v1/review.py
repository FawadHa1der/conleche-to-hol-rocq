"""Root source clearance of three held control transformations."""
import ast,datetime,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
A=E/'persistent-string-promotion-v13-control-adapter-source-v1';P=E/'persistent-string-promotion-v13-control-adapter-independent-v1'
checked={}
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and not p.is_symlink()and p.is_file()
 b=p.read_bytes();assert len(b)<=16*2**20
 d=hashlib.sha256(b).hexdigest();assert h is None or d==h,(str(p),d,h)
 assert str(p)not in checked or checked[str(p)]==d;checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
assert sys.flags.isolated and sys.dont_write_bytecode
peer=doc(P/'final-review.json','c1e01451adce17fd32015bd49792ccc099aef81e5a50cca2188a461d1cb5c745')
assert peer['source_review_passed']is True and peer['blocking_findings']==[] and peer['check_count']==358
assert peer['reviewer']=='/root/control_adapters/request_controls_peer'and peer['source_author']=='/root/control_adapters'
assert all(peer[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete','actual_control_invoked','actual_acceptance_created'))
for p,h in peer['checked_files'].items():read(p,h)
manifest=doc(P/'manifest.json','818cef9c2a9c88322f758150927bb9520d945dd908e76b7bda060a55a7dce719')
assert len(manifest['files'])==41
for p,h in manifest['files'].items():read(p,h)
freeze=doc(P/'freeze.json');assert freeze['manifest']=={'path':str(P/'manifest.json'),'sha256':checked[str(P/'manifest.json')]}
assert freeze['review']=={'path':str(P/'final-review.json'),'sha256':checked[str(P/'final-review.json')]}
source=read(A/'build.draft02.py','ff6c53226d00b23c3c18f869cbead411806bdf81ba8b0980227d07e01b577f87').decode()
old=read(A/'build.py',manifest['files'][str(A/'build.py')]).decode()
before="review.get('issuer','root')=='root'";after="review.get('issuer')=='root'"
assert old.count(before)==1 and old.replace(before,after)==source
tree=ast.parse(source)
for n in ast.walk(tree):
 if isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute):assert n.func.attr not in ('read_bytes','read_text','open','stat','lstat','create_owner','make_provider')
 if isinstance(n,ast.Call)and isinstance(n.func,ast.Name):assert n.func.id not in ('open','exec','eval')
assert "same(command,expected)"in source and "all remaining module AST unchanged"in source
assert "all existing helper definition bytes unchanged"in source
assert "accepted['actual_full_preparation_accepted']is True"in source
assert "PurePosixPath(source_path).parent"in source
read(Path(__file__))
record={'schema':'promotion_v13_control_adapter_root_source_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(checked.items())),'source':{'path':str(A/'build.draft02.py'),'sha256':checked[str(A/'build.draft02.py')]},'independent_source_review':{'path':str(P/'final-review.json'),'sha256':checked[str(P/'final-review.json')]},'independent_check_count':358,'explicit_root_issuer_required':True,'all_baseline_AST_and_helper_bytes_preserved_except_closed_literals':True,'three_roles':['capture_issue','writer_issue','post_request'],'historical_draft_and_interim_review_retained':True,'all_concrete_parameters_resolved':False,'concrete_source_placement_performed':False,'actual_control_invoked':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'persistent-string-promotion-v13-control-adapter-root-source-review-v1.json'
with p.open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'root_source_review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checked_files':len(checked),'full_port_complete':False},sort_keys=True))
