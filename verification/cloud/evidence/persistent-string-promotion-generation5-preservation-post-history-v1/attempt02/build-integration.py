"""Create an inert exact later-history job fragment from retained metadata only."""
import datetime,hashlib,json
from pathlib import Path
H=Path(__file__).parent
def doc(name,sha=None):
 p=H/name;b=p.read_bytes();h=hashlib.sha256(b).hexdigest();assert sha is None or h==sha;return json.loads(b),{'path':str(p),'sha256':h}
history,href=doc('history.json','d1ca965c059e4300efaf435035980b5397fcf1c94dc03f9aa28af033a23fc891')
validation,vref=doc('validation.json','10867f0d1e610746c44886c5dd087ce0a4af88039c42790149cd1513f24ef8e0')
checked=validation['checked_files'];outcome,_=doc('retained/outer-outcome.json');collection,_=doc('retained/tool-terminal-collection.json')
outer=Path(history['outer_outcome']['path']).parent
job={'session_id':64642,'role':'whole_failed_generation_preservation','collection':history['actual_tool_collection'],
 'outcome':history['outer_outcome'],'launch_start':{'path':str(outer/'launch-start.json'),'sha256':checked[str(outer/'launch-start.json')]},
 'collection_schema':collection['schema'],'outcome_schema':outcome['schema'],'exit_code':0,
 'receipt_refs':[{k:history['command_receipts'][0][k]for k in ('path','sha256')}],
 'actual_command_count':1,'all_command_receipts_listed':True,'control_pids':history['new_controls'],'preservation':None}
assert set(job)==set('session_id role collection outcome launch_start collection_schema outcome_schema exit_code receipt_refs actual_command_count all_command_receipts_listed control_pids preservation'.split())
assert job['receipt_refs'][0]['sha256']=='adfb505da98b033b9682793935c39529cce900745ca8e2061a88c5d796314455'
assert job['control_pids']==[109912,109914,109915,109916]
def save(name,data):
 p=H/name;b=(json.dumps(data,indent=2,sort_keys=True)+'\n').encode();p.open('xb').write(b);return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
jref=save('preservation-job-fragment.json',job)
contract={'schema':'persistent_string_promotion_generation5_post_history_integration_contract_v1',
 'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'history_delta':href,'validation':vref,'preservation_job_fragment':jref,
 'fragment_keys_match_existing_closed_later_history_job_schema':True,
 'scope':'Inert successful archive64642 job descriptor only. Full root post-disposition history must separately retain every prior ordinary job and append failed73700 with all115 receipts and finalized preservation disposition, then this successful preservation job.',
 'required_explicit_successor_route':'generation5 template/root-source/worker/recipe binding, exact untimed64642 complete3-call validation, and original chronology/control/receipt predicates. No generic schema fallback.',
 'required_prior_failure_route':'exact73700 stopped receipt65d940 with raw-15, complete115 receipts, preserved proof failure, and no origin acceptance.',
 'unchanged_prior_job_vectors_required':True,'required_complete_historical_leaders':467,'required_complete_controls':42,
 'per_poll_local_timestamps_available':False,'per_poll_clock_chronology_claimed':False,
 'independent_archive_acceptance_and_root_final_disposition_pending':True,
 'complete_root_post_disposition_history_created':False,'future_admission_anchor_finalized':False,'fresh_current_absence_observed':False,
 'ordinary_job_added_for_metadata_helpers':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
cref=save('integration-contract.json',contract)
print(json.dumps({'job_fragment':jref,'integration_contract':cref,'future_admission_anchor_finalized':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
