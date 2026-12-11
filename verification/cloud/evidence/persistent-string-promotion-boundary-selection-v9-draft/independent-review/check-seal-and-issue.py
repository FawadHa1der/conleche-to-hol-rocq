"""Bounded author-seal validation and independent metadata envelope issuance."""
from pathlib import Path
import datetime,hashlib,json,stat
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';H=C/'evidence/persistent-string-promotion-boundary-selection-v9-draft';O=H/'independent-review'
checks=[];pins={}
def need(x,n):
 if not x:raise AssertionError(n)
 checks.append(n)
def sha(b):return hashlib.sha256(b).hexdigest()
def ref(p,h):return {'path':str(p),'sha256':h}
def read(p,want=None):
 p=Path(p);a=p.lstat();need(stat.S_ISREG(a.st_mode)and a.st_nlink==1 and a.st_size<=16*2**20 and p.resolve()==p,'bounded stable metadata domain')
 b=p.read_bytes();z=p.lstat();need((a.st_ino,a.st_size,a.st_mtime_ns,a.st_ctime_ns)==(z.st_ino,z.st_size,z.st_mtime_ns,z.st_ctime_ns),'metadata identity stable')
 h=sha(b);need(want is None or h==want,'exact metadata hash');need(str(p)not in pins or pins[str(p)]==h,'stable repeated metadata hash');pins[str(p)]=h
 return b
inputs=json.loads(read(O/'review-inputs.json','7863966c8dbeef9a5c40d2e4908b1d0661d38c9c390a2a47dfd1ace71a1fcc72'))
def doc(r):return json.loads(read(r['path'],r['sha256']))
details_ref=ref(O/'final-review-details.json','4f4778fa68a06ed8a54a00dbc989b79cd2bfefd6356c280717b3f77273097cdf');details=doc(details_ref)
need(details['metadata_review_passed']is True and details['blocking_findings']==[],'independent complete reconstruction passed')
need(details['inputs']==inputs,'reconstruction bound exact supplied artifacts')
need((details['input_count'],details['total_stat_bytes'],details['ordinary_jobs'],details['leaders'],details['controls'],details['metadata_read_ledger_count'])==(13200,1930776005,11,585,59,1050),'independent counts match concrete final packet')
for path,h in details['checked_files'].items():need(path not in pins or pins[path]==h,'checked map merge conflict-free');pins[path]=h
manifest=doc(inputs['author_manifest']);freeze=doc(inputs['author_freeze']);terminal=doc(inputs['author_freeze_tool_return']);summary=doc(manifest['summary'])
need(manifest['schema']=='persistent_string_promotion_selection_v9_author_manifest_v1'and type(manifest['files'])is dict and manifest['file_count']==len(manifest['files'])==33,'exact33 author files')
lengths=[]
for path,h in manifest['files'].items():
 need(Path(path).parent==H or Path(path).is_relative_to(H),'author manifest stays in owned packet')
 lengths.append(len(read(path,h)))
need(max(lengths)==manifest['maximum_metadata_leaf_bytes']==4571618,'all frozen author metadata bounded')
need(manifest['active_source']==details['source'],'manifest binds reviewed active source')
need(freeze['schema']=='persistent_string_promotion_selection_v9_author_freeze_v1'and freeze['manifest']==inputs['author_manifest']and freeze['file_count']==33,'exact frozen author manifest')
need(freeze['binding']==inputs['binding']and freeze['history_selection']==inputs['history_selection']and freeze['source']==details['source'],'freeze binds final selection and reviewed source')
need(terminal['chunk_id']=='50ead3'and terminal['exit_code']==0,'exact successful freeze terminal retained')
value=json.loads(terminal['output']);need(value['manifest']==inputs['author_manifest']and value['freeze']==inputs['author_freeze']and value['summary']==manifest['summary'],'raw freeze output exact join')
need((value['input_count'],value['total_input_bytes_stat_only'],value['jobs'],value['leaders'],value['controls'])==(13200,1930776005,11,585,59),'raw freeze count join')
for k in ('binding','history_selection','configuration','finite_closure'):need(summary[k]==inputs[k],'author summary binds exact '+k)
need(summary['source']==details['source']and summary['input_count']==13200 and summary['metadata_reads']==1050,'summary exact source and counts')
assembly=doc(summary['actual_assembly_tool_return']);need(assembly['chunk_id']=='5ca064'and assembly['exit_code']==0,'exact successful assembly terminal retained')
a=json.loads(assembly['output']);need(a['binding']==inputs['binding']and a['history_selection']==inputs['history_selection']and a['closure']==inputs['finite_closure'],'raw assembly exact output descriptors')
need((a['input_count'],a['total_input_bytes_stat_only'],a['jobs'],a['leaders'],a['controls'],a['metadata_reads'])==(13200,1930776005,11,585,59,1050),'raw assembly count join')
for value in (manifest,freeze,summary,a):
 need(value['proof_acceptance']is value['full_port_complete']is value['execution_authorization']is value['actual_prepare_executed']is value['current_process_absence_observed']is value['selected_payload_contents_read']is False,'all retained metadata authority flags false')
actual=doc(ref(O/'final-reconstruction-tool-return.json','25858382265328d41207be3d3a235203c729c8b0ea9dc165ecca096b575e1da4'))
need(actual['chunk_id']=='c4ffad'and actual['exit_code']==0,'exact independent reconstruction return retained');a=json.loads(actual['output']);need(a['path']==details_ref['path']and a['sha256']==details_ref['sha256'],'independent return binds exact details')
refusal=doc(ref(O/'relative-input-refusal-tool-return.json','271cbda0fa043af4655e42333bbb2780c5e1ee01e9997cd19c96e038d538eadf'))
need(refusal['chunk_id']=='371d6a'and refusal['exit_code']==1 and 'owned concrete input file'in refusal['output'],'early relative-input refusal retained')
for p in sorted(O.iterdir()):
 if p.is_file():read(p)
seal={'schema':'persistent_string_promotion_selection_v9_independent_seal_validation_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'passed':True,'blocking_findings':[],'checks':checks,'checked_files':pins.copy(),'source_metadata_only':True,'selected_payload_contents_read':False,'actual_prepare_executed':False,'current_process_absence_observed':False,'execution_authorization':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
def save(p,v):
 b=(json.dumps(v,indent=2,sort_keys=True)+'\n').encode();need(len(b)<=16*2**20,'bounded owned output')
 with p.open('xb')as f:f.write(b)
 return ref(p,sha(b))
sealref=save(O/'author-seal-validation.json',seal);pins[sealref['path']]=sealref['sha256']
envelope={'schema':'persistent_string_promotion_boundary_selection_independent_review_v9','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'reviewer':'history_union_peer','scope':'Independent bounded source/JSON metadata reconstruction, exact ordered history and finite-map conservation, all selected leaf stat identities, and retained author/tool-return joins. Selected native payload contents were not opened; no preparation or process absence observation occurred.','metadata_review_passed':True,'blocking_findings':[],'checked_files':pins,'source':details['source'],'configuration':inputs['configuration'],'binding':inputs['binding'],'history_selection':inputs['history_selection'],'finite_closure':inputs['finite_closure'],'author_manifest':inputs['author_manifest'],'author_freeze':inputs['author_freeze'],'author_freeze_tool_return':inputs['author_freeze_tool_return'],'details':details_ref,'author_seal_validation':sealref,'input_count':13200,'total_stat_bytes':1930776005,'original_input_count':7719,'all7719predecessor_pins_conserved_after_exact_projection':True,'complete_selected_union_reconstructed':True,'exact_five_historical_projection_routes_verified':True,'applied_unique_projection_pairs':1,'ordinary_jobs':11,'leaders':585,'controls':59,'metadata_read_ledger_count':1050,'original_null_session_preserved':True,'source_prefix_incomplete_flags_preserved':True,'source_review_chronology_verified':True,'full_selected_leaf_stat_census_performed':True,'physical_validator_modified':False,'selected_payload_contents_read':False,'actual_prepare_executed':False,'current_process_absence_observed':False,'compiler_launch_authorized':False,'gate_issued':False,'execution_authorization':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False,'root_still_must_establish_current_history_completeness':True,'prior_refused_check_invocation':ref(O/'relative-input-refusal-tool-return.json','271cbda0fa043af4655e42333bbb2780c5e1ee01e9997cd19c96e038d538eadf')}
out=save(C/'persistent-string-promotion-boundary-selection-independent-review-v9.json',envelope)
print(json.dumps({'review':out,'seal_validation':sealref,'checked_files':len(pins),'seal_checks':len(checks),'input_count':13200,'total_stat_bytes':1930776005,'all_proof_runtime_authority_false':True},sort_keys=True))
