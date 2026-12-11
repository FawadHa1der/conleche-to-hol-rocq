"""Bind finite metadata review and author freeze; issue source-only peer envelope."""
import datetime,hashlib,json,shlex,stat,subprocess
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-boundary-selection-independent-v8';A=E/'persistent-string-promotion-boundary-selection-v8-draft'
FINAL=C/'persistent-string-promotion-boundary-selection-independent-review-v8.json'
assert not FINAL.exists() and not FINAL.is_symlink()
assert subprocess.run(['git','ls-files','--',str(FINAL.relative_to(R))],cwd=R,capture_output=True,check=True,text=True).stdout==''
checked={};buffers={};checks=[]
def need(v,m):
 if not v:raise AssertionError(m)
 checks.append(m)
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(x):return(json.dumps(x,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def read(p,h=None):
 p=Path(p);need(p.is_relative_to(C)or(p.is_relative_to(Path('/workspace/.proof-native'))and p.suffix=='.json'),'finite metadata/source domain')
 s=p.lstat();need(stat.S_ISREG(s.st_mode)and s.st_nlink==1 and p.resolve()==p and 0<s.st_size<=16*2**20,'bounded canonical metadata')
 b=p.read_bytes();t=p.lstat();need(len(b)==s.st_size and all(getattr(s,k)==getattr(t,k)for k in ('st_mode','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns')),'metadata identity stable')
 d=sha(b)
 if h is not None:need(d==h,'exact finite input digest')
 if str(p)in checked:need(checked[str(p)]==d,'repeated finite metadata stable')
 checked[str(p)]=d;buffers[str(p)]=b;return b
def doc(p,h=None):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def size_ref(p):return {**ref(p),'bytes':len(buffers[str(p)])}
review=doc(H/'source-metadata-review.json','e9fa88dedecd286fe271ed95b5df49d0b7d2809357986a380aba26ea8675eeb3')
need(review['source_and_metadata_review_passed']is True and review['blocking_findings']==[] and review['pure_fixture_count']==24 and len(review['checked_files'])==833,'completed independent source metadata review')
for p,h in review['checked_files'].items():read(p,h)
for n in ('review_retry_source_metadata.py','source-metadata-review-tool-collection.json','directory-creation-tool-collection.json','source-creation-tool-collection.json','finalize_review.py','finalize_review_v2.py','finalize-attempt01-tool-collection.json',*[f'preliminary-inspection-{i:02}.json'for i in range(1,10)]):read(H/n)
actual=doc(H/'source-metadata-review-tool-collection.json');tr=actual['tool_result'];printed=json.loads(tr['output'])
need(tr['chunk_id']=='d76723'and tr['exit_code']==0 and 'session_id'not in tr,'actual independent review terminal')
need(printed['review']==ref(H/'source-metadata-review.json')and printed['checked_files']==833 and printed['pure_fixtures']==24 and printed['checks']==4571,'actual independent review output')
manifest=doc(A/'manifest.json','4429b61eedde5e9e04a99312aba903b70c756c4c85ad50d683db8fa1675113eb')
need(manifest['file_count']==len(manifest['checked_files'])==len(manifest['file_refs'])==15,'author15-file manifest')
need({x['path']:x['sha256']for x in manifest['file_refs']}==manifest['checked_files'],'author manifest map/ref agreement')
for x in manifest['file_refs']:need(len(read(x['path'],x['sha256']))==x['bytes']<=16*2**20,'bounded author file size')
freeze=doc(A/'selection-freeze.json','b29c2999a533051e649ebb0cafd91ed26de8963686b1f177f85fec11a78e096b')
contract=doc(A/'contract.json','8cab269985a6d6a36ef3ef5b6dfbe956ab63dd3c77c28e83b732005f9b61392d')
need(freeze['manifest']==size_ref(A/'manifest.json'),'author freeze exact manifest')
for field,name in (('binding','boundary-bindings.draft.json'),('history_selection','history-selection.json'),('incremental_closure','incremental-closure.json')):need(freeze[field]==size_ref(A/name),'author freeze exact '+field)
need(freeze['input_count']==7719 and freeze['total_input_bytes_stat_only']==1666193488 and freeze['source_fixture_checks']==42,'author freeze exact counts')
need(contract['binding_fields_changed_only']==['recorded_utc','input_refs']and contract['base7570_physical_pins_exactly_preserved']is True and contract['history_companion_vector_changes']is False,'contract exact conservation')
need(contract['input_count']==7719 and contract['added_bounded_metadata_source_inputs']==149 and contract['post_disposition_jobs']==7 and contract['declared_worker_groups']==467 and contract['declared_control_pids']==42,'contract exact unions')
need(contract['source']==size_ref(A/'assemble.final.py')and contract['configuration']==size_ref(A/'configuration.final.json'),'contract exact executed source config')
assembly=doc(A/'assembly-tool-collection.json');start=assembly['start'];terminal=assembly['terminal']
need(start['tool']=='exec_command'and start['tool_result']['chunk_id']=='8cbaf7'and start['tool_result']['session_id']==20101 and start['tool_result']['output']==''and 'exit_code'not in start['tool_result'],'author actual assembly start')
need(terminal['tool']=='write_stdin'and terminal['arguments']['session_id']==20101 and terminal['arguments']['chars']==''and terminal['tool_result']['chunk_id']=='c936f5'and terminal['tool_result']['exit_code']==0 and 'session_id'not in terminal['tool_result'],'author actual assembly terminal')
need('recorded_utc'not in start and 'recorded_utc'not in terminal,'no invented assembly timestamps')
need(shlex.split(start['arguments']['cmd'])==['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','-I','-B','verification/cloud/evidence/persistent-string-promotion-boundary-selection-v8-draft/assemble.final.py','--config',str(A/'configuration.final.json')],'sole final assembler exact actual argv')
assembled=json.loads(terminal['tool_result']['output'])
for k,n in (('binding','boundary-bindings.draft.json'),('history_selection','history-selection.json'),('incremental_closure','incremental-closure.json')):need(assembled[k]==size_ref(A/n),'actual assembly output '+k)
for k,v in {'input_count':7719,'added_count':149,'total_input_bytes_stat_only':1666193488,'ordinary_jobs':7,'leaders':467,'controls':42,'metadata_reads':827}.items():need(type(assembled[k])is int and assembled[k]==v,'actual assembly counter '+k)
sourcechecks=doc(A/'source-checks.json');checkret=doc(A/'source-checks-tool-collection.json')['call']['tool_result']
need(checkret['chunk_id']=='98a11c'and checkret['exit_code']==0,'author fixture actual terminal')
need(json.loads(checkret['output'])['report_sha256']==checked[str(A/'source-checks.json')]and sourcechecks['check_count']==42 and sourcechecks['selection_build_or_census_called']is False,'author42 fixtures retained')
freezeret=doc(A/'freeze-tool-collection.json','593476ef908dc1850bc0b7161ade0ccc30160895e214d1cf34e9bc230db243de')['call']['tool_result']
need(freezeret['chunk_id']=='6d32a0'and freezeret['exit_code']==0 and 'session_id'not in freezeret,'author freeze actual terminal')
frozen=json.loads(freezeret['output'])
for k,n in (('freeze','selection-freeze.json'),('manifest','manifest.json'),('contract','contract.json'),('binding','boundary-bindings.draft.json'),('history_selection','history-selection.json')):need(frozen[k]==size_ref(A/n),'author freeze raw return exact '+k)
for record in (freeze,contract,assembly,sourcechecks):need(record['proof_acceptance']is False and record['full_port_complete']is False,'author no proof authority')
need(str(E/'persistent-string-promotion-boundary-selection-v7-draft/finite-metadata-closure.json')not in checked,'exact oversized V7 original excluded from reads/current pins')
limits={'full_selected_leaf_census_performed':False,'selected_payload_contents_read':False,'actual_prepare_executed':False,'current_process_absence_observed':False,'physical_validator_modified':False,'compiler_launch_authorized':False,'gate_issued':False,'proof_acceptance':False,'full_port_complete':False}
details={'schema':'persistent_string_promotion_selection_v8_final_independent_metadata_details_v1','reviewer':'history_union_peer','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'metadata_review_passed':True,'blocking_findings':[],
 'source_metadata_review':ref(H/'source-metadata-review.json'),'author_manifest':ref(A/'manifest.json'),'author_freeze':ref(A/'selection-freeze.json'),'author_freeze_tool_collection':ref(A/'freeze-tool-collection.json'),'actual_assembly_tool_collection':ref(A/'assembly-tool-collection.json'),
 'checks':checks,'check_count':len(checks),'source_metadata_assertions':4571,'pure_fixture_count':24,'input_count':7719,'original_input_count':7570,'added_count':149,'total_stat_bytes_declared':1666193488,'metadata_read_ledger_count':827,'ordinary_jobs':7,'leaders':467,'controls':42,
 'historical_failure_session':39652,'historical_failure_tool_terminal_exit':1,'historical_failure_selected_payload_reads':0,'failed_bootstrap_source_reads':1,'failed_separate_metadata_reads':6,'ordinary_history_increment_required':False,
 'source_read_scope':'Finite source and JSON metadata only. All149 added leaves and all827 declared metadata reads rehashed; original7570 physical input labels conserved without full payload reads or a new census. Author stat rows reviewed as declarations.',
 'sole_historical_projection':review['historical_projection'],'root_e0de_review_superseded_for_new_admission':True,'new_binding_and_history_companion_exactly_verified':True,'checked_files':dict(sorted(checked.items())),**limits}
b=enc(details)
with(H/'final-review-details.json').open('xb')as f:f.write(b)
checked[str(H/'final-review-details.json')]=sha(b)
envelope={'schema':'persistent_string_promotion_boundary_selection_independent_review_v8','reviewer':'history_union_peer','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'scope':'Independent static source, finite metadata/hash closure, retained tool-return joins and stat-declaration review of the additive retry selection after failed capture39652; no new physical census or preparation.',
 'metadata_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(checked.items())),
 'binding':ref(A/'boundary-bindings.draft.json'),'history_selection':ref(A/'history-selection.json'),'incremental_closure':ref(A/'incremental-closure.json'),'source':ref(A/'assemble.final.py'),'configuration':ref(A/'configuration.final.json'),
 'author_manifest':ref(A/'manifest.json'),'author_freeze':ref(A/'selection-freeze.json'),'details':ref(H/'final-review-details.json'),
 'input_count':7719,'original_input_count':7570,'added_count':149,'total_stat_bytes':1666193488,'metadata_read_ledger_count':827,'ordinary_jobs':7,'leaders':467,'controls':42,
 'all_original7570_pins_preserved_exactly':True,'ordinary_history_increment_required':False,'root_e0de_review_superseded_for_new_admission':True,'failed_capture_retained_as_control_evidence':True,'execution_authorization':False,**limits}
b=enc(envelope)
with FINAL.open('xb')as f:f.write(b)
print(json.dumps({'review':{'path':str(FINAL),'sha256':sha(b)},'details':ref(H/'final-review-details.json'),'checked_files':len(checked),'metadata_review_passed':True,'input_count':7719,'added_count':149,'full_port_complete':False},sort_keys=True))
