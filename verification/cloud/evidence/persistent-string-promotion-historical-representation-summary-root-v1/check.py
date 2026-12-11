"""Root pure summary-component source clearance; no payload or provider calls."""
import ast,datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
A=E/'persistent-string-promotion-historical-representation-summary-source-v1';P=E/'persistent-string-promotion-historical-representation-summary-independent-v1'
checked={}
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C) and p.is_file() and not p.is_symlink()
 b=p.read_bytes();assert len(b)<=16*2**20
 actual=hashlib.sha256(b).hexdigest();assert h is None or h==actual,(str(p),actual,h)
 assert str(p)not in checked or checked[str(p)]==actual;checked[str(p)]=actual;return b
def doc(p,h):return json.loads(read(p,h))
def walk(m):
 for p,h in m.items():read(p,h)
am=doc(A/'manifest.json','b77dbff90abf069980a51005ba5cf49bc20691a0061656ad35088198a91e8a9e')
af=doc(A/'freeze.json','ee9a15be94ccbef573ff225df30bb1a3627155018976d27e75f5e10320fe9ce3')
pm=doc(P/'manifest.json','b6a13887c87f6724b4442259124f8c536e52e5ae2cf8c350134c29ee572bc90f')
pf=doc(P/'freeze.json','b5d41a5e199acb0e1411768990d95b18e4005a862db88dbb93c2bcd3908427f2')
peer=doc(P/'review.json','d4ad5befe7a6777378e8b7f9d7be679640d488f56b2be95cf04128d92fadf2ca')
walk(am['files']);walk(pm['files']);walk(peer['checked_files'])
assert len(am['files'])==11 and len(pm['files'])==18 and peer['check_count']==246
assert peer['source_review_passed']is True and peer['blocking_findings']==[]
assert all(peer[k]is False for k in ('actual_payload_read','provider_executed','integrated_source_review_passed','execution_authorization','proof_acceptance','full_port_complete'))
assert peer['exact_closed_schedule_counters']=={'prepare-only':[2,1],'prepare+validate':[4,2],'guard-only':[2,1]}
source=read(A/'summary_contract.py','016d30d8b3769ffb3e23ef0d97faa4b4f91880ac1a1aa70bbd5a6944fae68277').decode()
tree=ast.parse(source)
public={n.name for n in tree.body if isinstance(n,ast.FunctionDef)and not n.name.startswith('_')}
assert public=={'validate_summary','compare_preparation_summaries'}
for n in ast.walk(tree):
 if isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute):assert n.func.attr not in ('read_bytes','read_text','open','create_owner','make_provider','summary','accounting')
 if isinstance(n,ast.Call)and isinstance(n.func,ast.Name):assert n.func.id not in ('open','eval','exec','compile','__import__')
read(Path(__file__))
report={'schema':'promotion_v13_historical_representation_summary_root_source_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],'checked_files':checked,'independent_source_review':{'path':str(P/'review.json'),'sha256':checked[str(P/'review.json')]},'author_source':{'path':str(A/'summary_contract.py'),'sha256':checked[str(A/'summary_contract.py')]},'independent_checks':246,'exact_authenticated_per_path_census_required':True,'logical_witnesses_compared_after_separate_accounting_validation':True,'integrated_source_review_passed':False,'provider_or_payload_operation_performed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'persistent-string-promotion-historical-representation-summary-root-source-review-v1.json'
with p.open('x')as f:json.dump(report,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checked_files':len(checked),'full_port_complete':False},sort_keys=True))
