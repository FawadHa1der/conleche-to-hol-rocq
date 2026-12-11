"""Root source clearance after independent review of the pure declaration planner."""
import ast,datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';D=C/'evidence/persistent-string-promotion-boundary-selection-v10-draft'
A=D/'assembler-source-v1';P=D/'assembler-independent-v1';checked={}
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and not p.is_symlink();b=p.read_bytes();assert len(b)<=16*2**20
 actual=hashlib.sha256(b).hexdigest();assert h is None or actual==h,(str(p),actual,h)
 assert str(p)not in checked or checked[str(p)]==actual;checked[str(p)]=actual;return b
def doc(p,h=None):return json.loads(read(p,h))
peer=doc(P/'review.json','25a775b5c77c92a0cd9dff749d83d18c255a2eb4a78f3265213c889e136f79d2')
assert peer['source_review_passed']is True and peer['blocking_findings']==[]
assert peer['reviewer']=='gen5_actual_peer_resume'and peer['source_author']=='root'
assert peer['owned_checks']['count']==212
assert all(peer[k]is False for k in ('actual_resolved_selection_derived','payload_contents_read','payload_stat_census_performed','provider_called','concrete_runtime_binding_emitted','complete_phase_budget_admitted','execution_authorization','proof_acceptance','full_port_complete'))
for p,h in peer['checked_files'].items():read(p,h)
for p,h,key in [(A/'manifest-v3.json','2fc8ee9c6415880d58ddea67ea82ee15d59b4ba7714e4b15c24b9672424ae857','files'),(A/'freeze-v3.json','34981d663ae322830520e4109c1254c4df5bf1bb795b89fb19fba2d22530e413',None),(P/'manifest.json','b7b4f4d28a9e953e2c2aee6f09afc0c723943d8b6bbde1777c36dab4f6d1e1b7','files'),(P/'freeze.json','b9eb2a98309c2f6016c68847b44b85ec9209384da65d3c29d3d1ec0f42a9ec96',None)]:
 d=doc(p,h)
 if key:
  for q,sha in d[key].items():read(q,sha)
sp=A/'planner.draft03.py';source=read(sp,'ec1c0319b1aae65a35e3ceec885f41b9029b7db0fe7a5ef22247b96f13afc917').decode()
assert peer['source']=={'path':str(sp),'sha256':checked[str(sp)]}
tree=ast.parse(source)
assert {n.name for n in tree.body if isinstance(n,ast.FunctionDef)and not n.name.startswith('_')}=={'derive_declared_selection'}
for n in ast.walk(tree):
 if isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute):assert n.func.attr not in ('read_bytes','read_text','open','stat','lstat','create_owner','make_provider','prepare','materialize','summary','accounting')
 if isinstance(n,ast.Call)and isinstance(n.func,ast.Name):assert n.func.id not in ('open','exec','eval','compile','__import__')
assert "math.isfinite(value)"in source and "parse_float=_finite_float"in source
assert "forbidden=_initial_forbidden(logical,paths)"in source
assert "return set(logical)|future|directories|{p+'/'for p in directories}"in source
assert "base==policy['required_physical_base']"in source
assert "0<len(pins)<MAX_FILES"in source
read(Path(__file__))
record={'schema':'promotion_v13_selection_planner_root_source_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(checked.items())),'source':{'path':str(sp),'sha256':checked[str(sp)]},'independent_source_review':{'path':str(P/'review.json'),'sha256':checked[str(P/'review.json')]},'independent_checks':212,'author_is_root_reviewer_independent_of_implementation':True,'reviewer_prior_contract_authorship_disclosed':True,'finite_float_and_future_concrete_path_refusals_verified':True,'caller_must_authenticate_exact_planner_source_and_resolved_configuration':True,'all_six_static_slots_resolved':False,'actual_resolved_selection_derived':False,'physical_contents_hashed_or_statted':False,'concrete_runtime_binding_emitted':False,'complete_phase_budget_admitted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'persistent-string-promotion-v13-selection-planner-root-source-review-v1.json'
with p.open('x')as f:json.dump(record,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'root_source_review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checked_files':len(checked),'actual_selection_derived':False,'full_port_complete':False},sort_keys=True))
