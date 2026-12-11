"""Root source clearance of held metadata adapters; no operational consumer called."""
import ast,datetime,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
A=E/'persistent-string-promotion-v13-post-acceptance-source-v1'
P=E/'persistent-string-promotion-v13-post-acceptance-integration-independent-v1'
checked={}
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C) and not p.is_symlink()
 b=p.read_bytes();assert len(b)<=16*2**20
 d=hashlib.sha256(b).hexdigest();assert h is None or d==h,(str(p),d,h)
 assert str(p)not in checked or checked[str(p)]==d;checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
assert sys.flags.isolated and sys.dont_write_bytecode
peer=doc(P/'final-review.json','21d70b7cbc017b20599c23113df56aacdef6ca01e3de58bc35079f643f169665')
assert peer['source_review_passed']is True and peer['blocking_findings']==[]
assert peer['check_count']==536 and peer['main_checks']==527 and peer['whole_source_conservation_checks']==9
assert all(peer[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete','actual_acceptance_created','actual_payload_verification_performed','real_provider_called'))
for p,h in peer['checked_files'].items():read(p,h)
manifest=doc(P/'manifest.json','408d72a25410f79ca9b98e9a3cf337a166f7adac1ac1c0b10ffa50844b59f46d')
freeze=doc(P/'freeze.json','e0164f4d16cde9bd784dee8226c61b8f3adae9f435000411d5a16c862b5b38b3c')
assert len(manifest['files'])==83 and freeze['manifest']['sha256']==checked[str(P/'manifest.json')]
for p,h in manifest['files'].items():read(p,h)
assert freeze['review']=={'path':str(P/'final-review.json'),'sha256':checked[str(P/'final-review.json')]}
for key in ('main_review','whole_source_conservation'):
 d=peer[key];doc(d['path'],d['sha256'])
builder=read(A/'build.py','2399b15ddcddd9afe74caa395455e385e4dab62f2d9d9b6612b39218eb86ebd1').decode()
fragment=read(A/'metadata_summary.py','784a426b80e929e9554fbf0cc4827f6732cc8326332ad5e47675132a45fa6b9d').decode()
for source in (builder,fragment):
 for n in ast.walk(ast.parse(source)):
  if isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute):assert n.func.attr not in ('read_bytes','read_text','open','stat','lstat','create_owner','make_provider','summary','accounting')
  if isinstance(n,ast.Call)and isinstance(n.func,ast.Name):assert n.func.id!='open'
assert "inventory_ref=outcome['files']['inventory']"in builder
assert "prepared_raw=read(D/'preparation-result.json',prepared_ref['sha256'])"in builder
assert "history_raw=read(D/'post-disposition-history.json',history_ref['sha256'])"in builder
assert "validated_historical_summary=validate_writer_summary_metadata" in builder
assert "'historical_representation':validated_historical_summary"in builder
assert "size=row['identity']['size']"in fragment
assert "type(size)is int and size>=0"in fragment
assert "hashlib.sha256(history_raw).hexdigest()==sha"in fragment
assert "sizes[path]=len(history_raw)"in fragment
assert "phase_mode='prepare-only'"in fragment and "phase_mode='prepare+validate'"in fragment
assert len(peer['current_base_exact_string_delta'])==6
read(Path(__file__))
record={'schema':'promotion_v13_post_acceptance_integration_root_source_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],'source_author':'/root/hol_next_execution_review','independent_reviewer':'/root/v11_source_resume','reviewer_identity_basis':'Agent assignment and completed independent review communicated in this task; the frozen review has no identity field.','checked_files':dict(sorted(checked.items())),'source':{'path':str(A/'build.py'),'sha256':checked[str(A/'build.py')]},'independent_source_review':{'path':str(P/'final-review.json'),'sha256':checked[str(P/'final-review.json')]},'independent_check_count':536,'held_source_transformer_only':True,'same_descriptor_authenticated_metadata_bytes_required':True,'writer_original_and_expanded_censuses_validated_separately':True,'current_base_exact_string_changes':6,'unchanged_nonpreparation_schemas_and_operational_predicates':True,'all_concrete_role_parameters_resolved':False,'concrete_operational_sources_generated':False,'final_phase_budget_admitted':False,'actual_acceptance_created':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'persistent-string-promotion-v13-post-acceptance-root-source-review-v1.json'
with p.open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'root_source_review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checked_files':len(checked),'full_port_complete':False},sort_keys=True))
