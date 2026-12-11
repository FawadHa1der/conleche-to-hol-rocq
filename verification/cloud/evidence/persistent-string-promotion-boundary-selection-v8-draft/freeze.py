"""Freeze the additive source/metadata packet; no selected payload reads."""
import datetime,hashlib,json,stat
from pathlib import Path
D=Path(__file__).parent
LIMIT=16*2**20
def encode(value):return (json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def read(path,expected=None):
 before=path.lstat();assert stat.S_ISREG(before.st_mode)and before.st_nlink==1 and before.st_size<=LIMIT and path.resolve()==path
 raw=path.read_bytes();after=path.lstat()
 for key in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'):assert getattr(before,key)==getattr(after,key)
 actual=hashlib.sha256(raw).hexdigest();assert expected is None or actual==expected
 return raw,{'path':str(path),'sha256':actual,'bytes':len(raw)}
def save(name,value):
 raw=encode(value);assert len(raw)<=LIMIT
 with(D/name).open('xb')as out:out.write(raw)
 return read(D/name)[1]
source=read(D/'assemble.final.py','1ef8cd6b9fa0252e16a1cebe2dcbe1076fbe7efa98cb710eb757b0178573de92')[1]
configuration=read(D/'configuration.final.json','8743149d2a7fd32c22356d8bc579d4fdecc9912326c1da2a2f99330847d7b596')[1]
binding=read(D/'boundary-bindings.draft.json','901088aa25be4a5260e53135d94b3afce3f78208e9354c1b53ae51fff488e5ac')[1]
history=read(D/'history-selection.json','999e6049c5150e82ebf307b423ebbb3f2952a6f4d8435b70e16cbea17e0128a3')[1]
closure_raw,closure_ref=read(D/'incremental-closure.json','5b096461fe63cdc2114adb7b35b8d1f48775a1a350d6c62a27ab0c729d427a11')
closure=json.loads(closure_raw)
assert closure['input_count']==7719 and closure['added_count']==149 and closure['total_input_bytes_stat_only']==1666193488
tool=json.loads(read(D/'assembly-tool-collection.json')[0])
assert tool['start']['tool_result']['session_id']==20101 and tool['terminal']['tool_result']['exit_code']==0
printed=json.loads(tool['terminal']['tool_result']['output'])
assert printed['binding']==binding and printed['history_selection']==history and printed['incremental_closure']==closure_ref
fixtures=json.loads(read(D/'source-checks.json','5d2b8d2917fe4608f7a9f8b29df04da1407cd485ff241714806a26c33830d70a')[0])
assert fixtures['check_count']==42 and all(v['passed']is True for v in fixtures['checks'])
contract=save('contract.json',{
 'schema':'persistent_string_promotion_selection_v8_source_metadata_contract_v1',
 'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'source':source,'configuration':configuration,'binding':binding,'history_selection':history,
 'unexecuted_preserved_prototype':'assemble.py',
 'sole_executed_assembler':'assemble.final.py',
 'input_count':7719,'added_bounded_metadata_source_inputs':149,'total_input_bytes_stat_only':1666193488,
 'base7570_physical_pins_exactly_preserved':True,
 'binding_fields_changed_only':['recorded_utc','input_refs'],
 'post_disposition_jobs':7,'declared_worker_groups':467,'declared_control_pids':42,
 'history_companion_vector_changes':False,
 'historical_collision_projection_scope':'Only exact root-review-v6/review.py +580877dc maps to the retained colliding source; original f339 remains physical and checked. The original e0de review is preserved as explicitly superseded historical evidence, never current admission.',
 'failed_capture_full_pass_payload_reads':0,
 'failed_capture_bootstrap_source_reads':1,
 'failed_capture_separate_metadata_reads':6,
 'failure_accountability_envelope':{'path':str(D.parent.parent/'persistent-string-promotion-boundary-preparation-v7-census-failure-independent-review-v1.json'),'sha256':'143aef81c461e097b6f97dd04d0a518b44fd8e624d439b63a09f1c74f59acca0'},
 'metadata_output_limit_bytes':LIMIT,
 'resource_caps_unchanged':{'files':8192,'leaf_bytes':256*2**20,'total_bytes':2*2**30},
 'all_publications_exclusive':True,
 'current_process_absence_observed':False,'actual_prepare_executed':False,
 'physical_validator_modified':False,'execution_authorization':False,
 'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False})
names=['assemble.py','assemble.final.py','configuration.final.json','test-source.py','source-checks.json','boundary-bindings.draft.json','history-selection.json','leaf-size-metadata-final.json','metadata-read-ledger.json','incremental-closure.json','source-creation-tool-collection.json','source-checks-tool-collection.json','assembly-tool-collection.json','freeze.py','contract.json']
assert {p.name for p in D.iterdir()}==set(names)
refs=[read(D/name)[1]for name in names]
manifest=save('manifest.json',{'schema':'persistent_string_promotion_selection_v8_author_manifest_v1','checked_files':{r['path']:r['sha256']for r in refs},'file_refs':refs,'file_count':len(refs),'metadata_read_ledger':read(D/'metadata-read-ledger.json')[1],'all_generated_metadata_bounded_to16_mib':True,'proof_acceptance':False,'full_port_complete':False})
frozen=save('selection-freeze.json',{'schema':'persistent_string_promotion_selection_v8_author_freeze_v1','manifest':manifest,'binding':binding,'history_selection':history,'incremental_closure':closure_ref,'input_count':7719,'total_input_bytes_stat_only':1666193488,'source_fixture_checks':42,'current_process_absence_observed':False,'actual_prepare_executed':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':manifest,'freeze':frozen,'contract':contract,'file_count':len(refs),'binding':binding,'history_selection':history,'input_count':7719,'total_input_bytes_stat_only':1666193488,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
