"""Seal independent held source review; no runtime authority or payload access."""
import hashlib,json
from pathlib import Path
O=Path(__file__).resolve().parent
def raw(path):
 data=Path(path).read_bytes();assert len(data)<=16*2**20;return data
def sha(data):return hashlib.sha256(data).hexdigest()
def save(name,value):
 data=(json.dumps(value,sort_keys=True,indent=2)+'\n').encode()
 with(O/name).open('xb')as f:f.write(data)
 return {'path':str(O/name),'sha256':sha(data)}
main=json.loads(raw(O/'review.json'));supp=json.loads(raw(O/'conservation-supplement.json'))
assert main['source_review_passed']is True and main['blocking_findings']==[] and main['check_count']==527
assert supp['source_conservation_passed']is True and supp['check_count']==9
checked=dict(main['checked_files'])
for path,digest in checked.items():assert sha(raw(path))==digest
names=['review.py','review.json','review-tool-return.json','check_conservation.py','conservation-supplement.json',
       'conservation-tool-return.json','attempt01/review.py','attempt01/tool-return.json','seal.py']
for name in names:checked[str(O/name)]=sha(raw(O/name))
peer=save('final-review.json',{
 'schema':'promotion_v13_post_acceptance_integration_independent_review_v1',
 'source_review_passed':True,'blocking_findings':[],
 'author_manifest':main['author_manifest'],'author_freeze':main['author_freeze'],
 'main_review':{'path':str(O/'review.json'),'sha256':checked[str(O/'review.json')]},
 'whole_source_conservation':{'path':str(O/'conservation-supplement.json'),'sha256':checked[str(O/'conservation-supplement.json')]},
 'check_count':536,'main_checks':527,'whole_source_conservation_checks':9,
 'checked_files':dict(sorted(checked.items())),
 'current_base_exact_string_delta':main['current_base_exact_string_delta'],
 'current_base_delta_scope':'Three functional bindings and three explanatory string labels; remaining AST and all producer/origin/resource predicates preserved.',
 'metadata_authority':'Exactly descriptor-bound inventory/history/preparation parses; same authenticated raw history supplies generated-history size. Writer uses complete authenticated inventory per-path sizes, not estimates or fabricated buffers.',
 'conservation':'Preparation and writer post entire remaining module AST independently equals frozen baseline after only enumerated edits. All non-preparation schemas, exact result/gate comparisons, journals, terminal and freshness predicates retained.',
 'fixture_scope':'All summary/inventory/recipe/job and generated source-candidate data are explicitly fictional in-memory tests. Real fixed source and policy metadata only; no actual payload verification or provider execution.',
 'allocation_obligations':main['allocation_obligations'],
 'retained_harness_failure':'attempt01 source locator error retained with exact return; consumer sources unchanged. Corrected harness and whole-AST supplement passed.',
 'final_concrete_sources_cleared':False,'final_physical_selection_complete':False,
 'actual_consumer_main_called':False,'real_provider_called':False,'real_preparation_called':False,
 'actual_acceptance_created':False,'actual_payload_verification_performed':False,
 'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
checked[peer['path']]=peer['sha256']
manifest=save('manifest.json',{'schema':'promotion_v13_post_acceptance_integration_independent_manifest_v1',
 'files':dict(sorted(checked.items())),'file_count':len(checked),'canonical_review':peer,
 'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=save('freeze.json',{'schema':'promotion_v13_post_acceptance_integration_independent_freeze_v1',
 'manifest':manifest,'review':peer,'source_review_passed':True,
 'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'review':peer,'manifest':manifest,'freeze':freeze,'file_count':len(checked)},sort_keys=True))
