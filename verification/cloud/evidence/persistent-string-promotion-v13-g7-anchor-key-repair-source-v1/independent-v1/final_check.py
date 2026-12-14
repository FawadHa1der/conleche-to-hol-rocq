"""Authenticate placed candidate and inspect retained harness evidence, no rerun."""
import ast,hashlib,json
from pathlib import Path
O=Path(__file__).parent;G=O.parent;C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
checked={};sizes={};checks=[]
def read(p,h=None,size=None):
 p=Path(p);assert p.is_relative_to(C)
 with p.open('rb')as f:b=f.read(16*2**20+1)
 digest=hashlib.sha256(b).hexdigest();assert len(b)<=16*2**20 and(h is None or h==digest)and(size is None or size==len(b))
 assert str(p)not in checked or checked[str(p)]==digest
 checked[str(p)]=digest;sizes[str(p)]=len(b);return b
def check(label,v):
 assert v,label
 checks.append(label)
def doc(p,h=None):return json.loads(read(p,h))
prior=doc(O/'review.json','53830fe3c12d9dbe7dfa094a235b8be04d1ffc05e5c997c1eb820125a2de8ecb')
prior_manifest=doc(O/'source-manifest.json','4220995178d12a3b1201ebe2a0c969e5cabcc246f68bad4a3a41999ed1bd0e9d')
prior_freeze=doc(O/'freeze.json','b1a40714477360f755303a1ed79c0b08626e57356a818448188d8c1466078c55')
check('prior independent review and seal unchanged',prior_freeze['checks']==53 and prior_freeze['rejections']==34 and len(prior_manifest['checked_files'])==12)
regression=doc(G/'regression.json','077d4649b254086f427a62eada98a1a4bfd99daad3341a77acf83c257bc87360')
candidate=read(G/'recovery_operational_v13.candidate.py','ce4f8d19603a8aebec602285b1224641dd70be29910693455839c80b878005bd',208248)
check('placed candidate equals independent predicted full-source digest',hashlib.sha256(candidate).hexdigest()==prior['predicted_single_key_candidate_sha256'])
source=read(prior['source']['path'],prior['source']['sha256'],208248)
old=b"V13_G7_ANCHORS['source_root']";new=b"V13_G7_ANCHORS['root_source']"
check('placed candidate exact one-key replacement only',source.count(old)==1 and candidate==source.replace(old,new))
check('canonical source unchanged',checked[prior['source']['path']]=='e9c7341963134cadde79b32db7d5b793f3361e2fae1c294004fe6cdbad8db588')
check('regression exact source and candidate descriptors',regression['source']==dict(prior['source'],bytes=208248)and regression['candidate']=={'path':str(G/'recovery_operational_v13.candidate.py'),'sha256':prior['predicted_single_key_candidate_sha256'],'bytes':208248})
check('regression exact355 checks and43 rejections',regression['check_count']==len(regression['checks'])==355 and regression['rejection_count']==len(regression['rejections'])==43)
check('regression adjacent inventory agrees with independent scope',regression['literal_anchor_access_count']==len(prior['static_anchor_accesses'])==112 and len(regression['dynamic_anchor_accesses'])==len(prior['dynamic_anchor_accesses'])==6)
check('regression map handoffs agree with independent complete maps',regression['complete_map_stub_handoffs']==[{'tag':r['tag'],'source_ref':r['source_ref'],'entry_count':r['map_count'],'canonical_sha256':r['map_sha256']}for r in prior['successful_stub_handoffs']])
check('regression explicit source-only/no-credit limits',regression['source_candidate_only']is True and all(regression[k]is False for k in ['canonical_source_executed','provider_executed','archive_or_payload_read','actual_target_writes','later_history_validated','full_preparation_validated','execution_authorization','proof_acceptance','full_port_complete']))
pins=regression['bounded_authenticated_metadata']
check('author finite17 metadata census',len(pins)==17 and sum(r['bytes']for r in pins.values())==6479411)
for p,value in pins.items():
 read(p,value['sha256'],value['bytes'])
 check('reauthenticated author finite source metadata '+p,True)
harness=read(G/'build-and-check.py');htree=ast.parse(harness)
execs=[n for n in ast.walk(htree)if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='exec']
check('harness one exec targets extracted AST module only',len(execs)==1 and ast.unparse(execs[0].args[0]).startswith('compile(ast.Module(body=selected,'))
extract=next(n for n in htree.body if isinstance(n,ast.FunctionDef)and n.name=='extracted')
extract_text=ast.get_source_segment(harness.decode(),extract)
check('harness extracts exact helper and four dependencies',"names = {'need', 'exact', 'same', 'flags', FUNCTION}"in extract_text and 'len(selected) == 5'in extract_text)
check('harness execution namespace uses recording stub and restricted builtins',"namespace['v13_representation_checked_map'] = spy"in extract_text and "namespace['__builtins__']"in extract_text)
spy=next(n for n in htree.body if isinstance(n,ast.FunctionDef)and n.name=='spy')
check('recording spy does only append supplied args',len(spy.body)==1 and ast.unparse(spy.body[0])=='calls.append(args)')
check('harness only compiles full candidate without execution',"compile(after, '<candidate-parse-only>', 'exec')"in harness.decode())
check('harness does not invoke operational/provider entrypoints',not({n.func.id if isinstance(n.func,ast.Name)else n.func.attr if isinstance(n.func,ast.Attribute)else ''for n in ast.walk(htree)if isinstance(n,ast.Call)}&{'later_history','prepare','make_provider','create_owner','open_g7_map','_verify_archive','scan'}))
terminal=doc(G/'author-tool-return.json');summary=json.loads(terminal['output'])
check('author completed actual return16c12b',terminal['chunk_id']=='16c12b'and terminal['exit_code']==0 and 'session_id'not in terminal)
check('author stdout binds exact candidate/report/census',summary['candidate_sha256']==checked[str(G/'recovery_operational_v13.candidate.py')]and summary['candidate_bytes']==208248 and summary['regression_sha256']==checked[str(G/'regression.json')]and summary['checks']==355 and summary['rejections']==43 and summary['metadata_count']==17 and summary['metadata_bytes']==6479411 and summary['full_port_complete']is False)
failed=doc(G/'author-first-tool-return.json');failed_source=read(G/'build-and-check.failed01.py')
check('failed author attempt585442 preserved',failed['chunk_id']=='585442'and failed['exit_code']==1 and 'G7 map contexts use fixed list schema'in failed['output'])
check('successful harness explicitly checks actual dictionary schema',b"check(type(contexts) is dict, 'G7 map contexts use fixed dictionary schema')"in harness and b"check(type(contexts) is list, 'G7 map contexts use fixed list schema')"in failed_source)
failed_tree=ast.parse(failed_source)
failed_writes=[n.lineno for n in ast.walk(failed_tree)if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='write']
check('failed harness emits candidate only after schema check/test body',bool(failed_writes)and min(failed_writes)>134)
read(G/'candidate.diff')
result={'schema':'promotion_v13_g7_anchor_key_final_candidate_independent_review_v1','candidate_source_review_passed':True,'blocking_findings':[],'candidate':regression['candidate'],'author_harness':{'path':str(G/'build-and-check.py'),'sha256':checked[str(G/'build-and-check.py')]},'author_regression':{'path':str(G/'regression.json'),'sha256':checked[str(G/'regression.json')]},'prior_independent_freeze':{'path':str(O/'freeze.json'),'sha256':checked[str(O/'freeze.json')]},'checks':checks,'check_count':len(checks),'checked_files':dict(sorted(checked.items())),'completed_tests_rerun':False,'entire_candidate_bytes_match_independent_prediction':True,'old_freeze_preserved':True,'canonical_source_executed':False,'provider_or_runtime_or_proof_executed':False,'archive_or_selected_payload_read_or_statted':False,'actual_target_writes':False,'proof_credit':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
b=(json.dumps(result,sort_keys=True,indent=2)+'\n').encode()
with(O/'final-review.json').open('xb')as f:f.write(b)
print(json.dumps({'review_sha256':hashlib.sha256(b).hexdigest(),'checks':len(checks),'metadata_pins':len(checked),'candidate_source_review_passed':True,'completed_tests_rerun':False,'full_port_complete':False},sort_keys=True))
