"""Freeze only bounded authored source/metadata; never selected payload bytes."""
import datetime,hashlib,json,stat
from pathlib import Path
D=Path(__file__).parent;MAX=16*2**20
flags={'execution_authorization':False,'actual_prepare_executed':False,'selected_payload_contents_read':False,'current_process_absence_observed':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
def read(p):
 before=p.lstat();assert stat.S_ISREG(before.st_mode)and before.st_nlink==1 and before.st_size<=MAX and p.resolve()==p
 raw=p.read_bytes();after=p.lstat();assert tuple(getattr(before,k)for k in ('st_dev','st_ino','st_size','st_mtime_ns','st_ctime_ns'))==tuple(getattr(after,k)for k in ('st_dev','st_ino','st_size','st_mtime_ns','st_ctime_ns'))
 return raw
def ref(p):return {'path':str(p),'sha256':hashlib.sha256(read(p)).hexdigest()}
def save(p,d):
 b=(json.dumps(d,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();assert len(b)<=MAX
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
binding=json.loads(read(D/'boundary-bindings.draft.json'));closure=json.loads(read(D/'finite-closure.json'));hist=json.loads(read(D/'history-selection.json'));ledger=json.loads(read(D/'metadata-read-ledger.json'));census=json.loads(read(D/'leaf-size-metadata-final.json'))
assert len(binding)==17 and len(binding['input_refs'])==13200 and len(binding['post_disposition_jobs'])==11 and len(binding['all_known_control_pids'])==59
assert hist['leader_count']==585 and hist['control_count']==59 and hist['jobs']==binding['post_disposition_jobs']and hist['jobs'][3]['session_id']is None
assert sum(row['size']for row in census['rows'].values())==census['total_input_bytes_stat_only']==1930776005
assert set(census['rows'])==set(binding['input_refs'])
assert len(ledger['checked_metadata_files'])==1050 and all(binding['input_refs'].get(p)==r['sha256']for p,r in ledger['checked_metadata_files'].items())
assert closure['configuration']==ref(D/'configuration.final.json')and closure['binding']==ref(D/'boundary-bindings.draft.json')
assert len(binding['input_refs'])<16384 and 1930776005<2*2**30 and max(r['size']for r in census['rows'].values())<=256*2**20
assert hashlib.sha256(read(D/'assemble-v4.py')).hexdigest()=='f627d9807d6f5d5ba37e2a0a1ed630f7113cbe955b65b8b5d470f84246eefceb'
summary={'schema':'persistent_string_promotion_selection_v9_author_summary_v1','source':ref(D/'assemble-v4.py'),'binding':ref(D/'boundary-bindings.draft.json'),'configuration':ref(D/'configuration.final.json'),'history_selection':ref(D/'history-selection.json'),'finite_closure':ref(D/'finite-closure.json'),'source_checks':ref(D/'source-checks-v2.json'),'actual_assembly_tool_return':ref(D/'assembly-tool-return.json'),'source_check_count':55,'input_count':13200,'total_input_bytes_stat_only':1930776005,'ordinary_jobs':11,'leaders':585,'controls':59,'metadata_reads':1050,'all_metadata_read_labels_are_selected_exact_pins':True,'original_null_session_preserved':True,'all_prior7719_pins_conserved_under_exact_projection':True,'only_authorized_count_ceiling_changed':True,'root_still_must_clear_final_selection_and_complete_history':True,**flags}
summaryref=save(D/'author-summary.json',summary)
paths=sorted(p for p in D.iterdir()if p.is_file()and p.name not in ('manifest.json','freeze.json','freeze-tool-return.json'))
files={str(p):hashlib.sha256(read(p)).hexdigest()for p in paths}
manifest={'schema':'persistent_string_promotion_selection_v9_author_manifest_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'active_source':ref(D/'assemble-v4.py'),'files':files,'file_count':len(files),'maximum_metadata_leaf_bytes':max(p.stat().st_size for p in paths),'summary':summaryref,**flags}
mref=save(D/'manifest.json',manifest)
freeze=save(D/'freeze.json',{'schema':'persistent_string_promotion_selection_v9_author_freeze_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'manifest':mref,'source':ref(D/'assemble-v4.py'),'binding':ref(D/'boundary-bindings.draft.json'),'history_selection':ref(D/'history-selection.json'),'file_count':len(files),'independent_final_review_pending':True,**flags})
print(json.dumps({'manifest':mref,'freeze':freeze,'summary':summaryref,'files':len(files),'largest_metadata_leaf':manifest['maximum_metadata_leaf_bytes'],'input_count':13200,'total_input_bytes_stat_only':1930776005,'jobs':11,'leaders':585,'controls':59,**flags},sort_keys=True))
