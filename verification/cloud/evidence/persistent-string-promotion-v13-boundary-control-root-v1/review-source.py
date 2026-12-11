"""Root clearance of corrected held capsule/confirmer source; no actual controls."""
import ast,datetime,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
A=E/'persistent-string-promotion-v13-control-adapter-source-v1/capsule-source-v1';P=E/'persistent-string-promotion-v13-boundary-control-independent-v2';checked={}
SOURCE='fee660bebbf710a594b8650db494cb28072c1f8f764fd0f8f2870b523652a1ec'
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and not p.is_symlink()and p.is_file()
 b=p.read_bytes();assert len(b)<=32*2**20
 sha=hashlib.sha256(b).hexdigest();assert h is None or sha==h,(str(p),sha,h)
 assert str(p)not in checked or checked[str(p)]==sha;checked[str(p)]=sha;return b
def doc(p,h=None):return json.loads(read(p,h))
assert sys.flags.isolated and sys.dont_write_bytecode
peer=doc(P/'review.json','6ff0bba47548d7497e36c2fe832820faa224b5fd4341e54bb9de89e8f1f581dd')
assert peer['source_review_passed']is True and peer['blocking_findings']==[] and peer['check_count']==443 and peer['late_loop_independent_check_count']==15
assert peer['acyclic_two_fixed_nine_NULL_template_validated']is True
for k in ('runtime_admission','execution_authorization','proof_acceptance','full_port_complete','actual_control_invoked','actual_acceptance_created'):assert peer[k]is False
for p,h in peer['checked_files'].items():read(p,h)
manifest=doc(P/'manifest.json','8eaba3de49a3976ca37cbd95dacdc2cd4ea57aa3ebef76d10250dde7d12e8f9d')
assert len(manifest['files'])==72
for p,h in manifest['files'].items():read(p,h)
doc(P/'freeze.json','cb4677eb1bc4d9b88d691bb4b2520fbaa1146e92902a929632c10bf56a24b531')
blocker=doc(P/'template-cycle-blocker.json','5a880145111a10016fdab7bdf6376fb55e94502aede6434af05bbfccb77d49c1')
source=read(A/'build.draft05.py',SOURCE).decode()
fragment=read(A/'extra_closure.py','630284c3a7ca1e36d85963df747027577eebf8e579f4c4fa8572337590c0c74e').decode()
for n in ast.walk(ast.parse(source)):
 if isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute):assert n.func.attr not in ('read_bytes','read_text','open','stat','lstat','create_owner','make_provider')
 if isinstance(n,ast.Call)and isinstance(n.func,ast.Name):assert n.func.id not in ('open','exec','eval')
assert "own root review SHA must remain NULL"in source
assert "expected_capsule[k]={'path':p,'sha256':None}"in source
assert "concrete boundary source clearance covers exact template"in source
assert "actual accepted descriptor in its exact checked map"in source
assert "before='total=0;sizes={}';after='validate_expanded_closure()\\n'+before"in source
assert "assert len(pins)==EXPECTED_U_FILES and total==EXPECTED_U_BYTES"in source
assert "128*2**20 if p == A/'physical-capture.json' else 64*2**20"in source
assert "prepared['complete_input_refs']=={**binding['input_refs'],path:digest}"in fragment
assert "assert len(pins)<=16382"in fragment
assert "assert all(pins.get(path)==digest for path,digest in prior.items())"in fragment
old_capsule=doc(E/'persistent-string-promotion-final-boundary-review-source-v6/capsule-template.json','5d0da32e9ef2c297ef50199c52875ae12238c141370550bd8c3e5681d3d6960e')
null={k for k,v in old_capsule.items()if type(v)is dict and v.get('sha256','not-null')is None}
assert null=={'root_source_review','original_preparation','preparation_collection','preparation_outcome','scan_activation','scan_collection','scan_outcome','scan_raw','final_absence'}
old_issuer=read(E/'persistent-string-promotion-final-boundary-review-root-launch-v8/issue-capsule.py','e283c49485e00c3a28e6361d5cbba2e63fb008e4d76d64cc784f4a165de732b1').decode()
assert old_issuer.index("v=template[k];raw=read(v['path'],v['sha256'])")<old_issuer.index('total=0;sizes={}')
read(Path(__file__))
record={'schema':'promotion_v13_boundary_control_root_source_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(checked.items())),'source':{'path':str(A/'build.draft05.py'),'sha256':SOURCE},'independent_source_review':{'path':str(P/'review.json'),'sha256':checked[str(P/'review.json')]},'independent_main_checks':443,'independent_late_loop_checks':15,'draft04_not_cleared_due_template_hash_cycle':True,'retained_supersession_record':{'path':str(P/'template-cycle-blocker.json'),'sha256':checked[str(P/'template-cycle-blocker.json')]},'two_fixed_nine_NULL_template_and_late_authenticated_fill_preserved':True,'full_U_checked_after_all_late_metadata_additions':True,'only_named_controls_and_explicit_shallow_review_maps_added':True,'same_two_bounded_direct_directories':True,'prior_SC_plus_H_and_existing_caps_preserved':True,'all_concrete_parameters_resolved':False,'final_U_selected':False,'actual_control_invoked':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'persistent-string-promotion-v13-boundary-control-root-source-review-v1.json'
with p.open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'root_source_review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checked_files':len(checked),'full_port_complete':False},sort_keys=True))
