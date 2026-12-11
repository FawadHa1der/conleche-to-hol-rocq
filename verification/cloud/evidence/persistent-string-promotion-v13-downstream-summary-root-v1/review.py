"""Root clearance of held three-role source transformer; no concrete roles executed."""
import ast,datetime,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
A=E/'persistent-string-promotion-v13-downstream-summary-integration-source-v1';checked={}
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C) and not p.is_symlink();b=p.read_bytes();assert len(b)<=16*2**20
 d=hashlib.sha256(b).hexdigest();assert h is None or d==h,(str(p),d,h)
 assert str(p)not in checked or checked[str(p)]==d;checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
assert len(sys.argv)==3 and sys.flags.isolated and sys.dont_write_bytecode
pp=Path(sys.argv[1]);peer=doc(pp,sys.argv[2])
assert peer['source_review_passed']is True and peer['blocking_findings']==[]
assert peer.get('reviewer')!='root' and all(peer[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete'))
for p,h in peer['checked_files'].items():read(p,h)
manifest=doc(A/'manifest.json','0849ef7b18637951a6e363c7144622d3a381aabc8f2683ec5bb13fc8179d518c')
freeze=doc(A/'freeze.json','d54990aaf9794992bbe5b229c524d16d1c66e7baddf36d442be04568a2a15fab')
assert len(manifest['files'])==31
for p,h in manifest['files'].items():read(p,h)
builder=read(A/'build.py','3a25e4cc1e7e5e7d0b2bccbd93294dcf1ad28482dc5608a3bb44ccb4d942289f').decode()
shared=read(A/'retained_summary.py','4784802536acbf98ab0a3fce054a835c1252b68306ef322733dbf4a7ca08dc69').decode()
fragments=read(A/'integration_fragments.py','98e7307e50b11235c4c1f60459f13c85f519dc715ff362f4a6eecaec1b8dd51e').decode()
for source in (builder,shared,fragments):
 for n in ast.walk(ast.parse(source)):
  if isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute):assert n.func.attr not in ('read_bytes','read_text','open','stat','lstat','create_owner','make_provider','summary','accounting')
  if isinstance(n,ast.Call)and isinstance(n.func,ast.Name):assert n.func.id!='open'
assert "prepared_context=returned"in builder and "validate_materialized_summary(materialized,pins,buffers)"in builder
assert "phase_mode='prepare-only'"in fragments and "phase_mode='prepare+validate'"in fragments
assert "original_physical_pins=original['complete_input_refs']"in fragments
assert "memory.buffers[p]is raw for p,raw in buffers.items()"in fragments
assert "buffers[path]"in shared and "namespace['POLICY_SHA256']==HISTORICAL_SUMMARY_POLICY['sha256']"in shared
pending=doc(A/'PARAMETERS.pending.json');known=doc(A/'PARAMETERS.known.json')
assert pending['dependencies']['physical_selection']is None and known['dependencies']['physical_selection']is None
assert known['dependencies']['materializer']['sha256']=='5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71'
assert known['dependencies']['materializer_root_review']['sha256']=='aba1a9306377b4ca93ca66ad98700e3af75688d872bf1d4377a90688fd625188'
read(Path(__file__))
record={'schema':'promotion_v13_downstream_summary_integration_root_source_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(checked.items())),'source':{'path':str(A/'build.py'),'sha256':checked[str(A/'build.py')]},'independent_source_review':{'path':str(pp),'sha256':sys.argv[2]},'held_transformer_only':True,'capture_summary_uses_complete_returned_memory_with_history':True,'both_preparation_summaries_have_separate_authenticated_censuses':True,'writer_same_prepared_tuple_required':True,'nested_materialized_summary_requires_prepare_plus_validate':True,'boundary_bootstrap_policy_raw_copy_and_parsed_objects_require_separate_phase_accounting':True,'all_final_role_parameters_resolved':False,'concrete_operational_sources_generated':False,'final_physical_phase_budget_admitted':False,'actual_provider_or_runtime_operation_performed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'persistent-string-promotion-v13-downstream-summary-root-source-review-v1.json'
with p.open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'root_source_review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checked_files':len(checked),'concrete_roles_generated':False,'full_port_complete':False},sort_keys=True))
