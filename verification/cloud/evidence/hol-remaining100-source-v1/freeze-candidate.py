"""Freeze the unexecuted candidate; source/accepted small metadata only."""
import hashlib,json,re,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[4];C=ROOT/'verification/cloud';HERE=Path(__file__).parent
sys.path.insert(0,str(C))
import hol_remaining100_contract_v1 as c
from hol_remaining100_snapshot_v1 import Snapshot
s=Snapshot();d=c.load_contract(s);sources,exports=c.source_contract(s,d)
core=s.json(d['ancestor_builds'][0]['result'],d['ancestor_builds'][0]['result_sha256'])
p=C/'remaining100-linux-plan-v1.json';previous=p.read_bytes();(HERE/'draft-plan-01.json').write_bytes(previous)
plan=json.loads(previous);plan['source_contract_sha256']=c.CONTRACT_SHA
plan['source_and_helper_pins']={name:s.file(name)for name in plan['source_and_helper_pins']}
plan['recipe']=c.recipe(d,Path(plan['build_dir']),core);s.finish()
p.write_text(json.dumps(plan,indent=2,sort_keys=True)+'\n')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
plan_sha=sha(p)
producer=C/'rebuild_hol_remaining100_v1.py';producer.write_text(re.sub(r"PLAN_SHA = '[0-9a-f]+'","PLAN_SHA = '"+plan_sha+"'",producer.read_text(),count=1));producer_sha=sha(producer)
auditor=C/'review_hol_remaining100_v1.py';t=auditor.read_text();t=re.sub(r"PLAN_SHA = '[0-9a-f]+'","PLAN_SHA = '"+plan_sha+"'",t,count=1);t=re.sub(r"PRODUCER_SHA = '[0-9a-f]+'","PRODUCER_SHA = '"+producer_sha+"'",t,count=1);auditor.write_text(t)
names=['remaining100-contract-v1.json','remaining100-linux-plan-v1.json','rebuild_hol_remaining100_v1.py','review_hol_remaining100_v1.py','hol_remaining100_snapshot_v1.py','hol_remaining100_contract_v1.py','hol_remaining100_evidence_v1.py','test_hol_remaining100_v1.py','HOL_REMAINING100_RECONSTRUCTION_V1.md',*c.CONTROL_NAMES]
record={'schema':'hol_remaining100_candidate_freeze_v1','status':'frozen_source_candidate_pending_independent_review','full_port_complete':False,'ready':False,'authorized':False,'accepted':False,
 'producer_or_proof_or_kernel_or_lock_executed':False,'active_native_stage_or_prefix_scanned':False,'source_count':len(sources),'export_count':len(exports),'command_count':len(plan['recipe']),
 'pins':{str((C/n).relative_to(ROOT)):sha(C/n)for n in names},'scope':c.SCOPE,
 'snapshot_draft_rejection':{'draft_sha256':sha(HERE/'rejected-terminal-order-draft/hol_remaining100_snapshot_v1.py'),'reproducer_sha256':sha(HERE/'rejected-terminal-order-draft/reproduce.py'),'diagnostic_sha256':sha(HERE/'rejected-terminal-order-draft/diagnostic.json')},
 'failure_preservation':'Data preparation typo failed before output; earlier terminal-order draft rejected via synthetic counterexample; no actual proof attempts.'}
with (HERE/'freeze.json').open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'producer_sha256':producer_sha,'auditor_sha256':sha(auditor),'plan_sha256':plan_sha,'freeze_sha256':sha(HERE/'freeze.json')}))
