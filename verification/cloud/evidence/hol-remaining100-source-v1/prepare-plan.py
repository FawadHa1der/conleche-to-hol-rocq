"""Build a source-only command preview from frozen accepted small metadata."""
import hashlib,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[4];C=ROOT/'verification/cloud';sys.path.insert(0,str(C))
import hol_remaining100_contract_v1 as c
from hol_remaining100_snapshot_v1 import Snapshot
s=Snapshot();d=c.load_contract(s);c.source_contract(s,d)
core=s.json(d['ancestor_builds'][0]['result'],d['ancestor_builds'][0]['result_sha256'])
build=Path('/workspace/.proof-native/hol-linux-remaining100-v1')
commands=c.recipe(d,build,core)
paths=[C/n for n in ['remaining100-contract-v1.json','hol_remaining100_contract_v1.py','hol_remaining100_snapshot_v1.py','hol_remaining100_evidence_v1.py','hol_export_ownership_v1.py','linux_job.py','hol_evidence.py',*c.CONTROL_NAMES]]
pins={str(p):s.file(p)for p in paths};s.finish()
plan={'schema':'hol_remaining100_linux_plan_v1','status':'source_only_requires_root_and_independent_review','ready':False,'authorized':False,'accepted':False,
 'full_port_complete':False,'proof_acceptance':False,'compiler_or_HOL_executed':False,
 'build_dir':str(build),'evidence_dir':'/workspace/.proof-native/hol-linux-remaining100-evidence-v1',
 'source_contract_sha256':c.CONTRACT_SHA,'source_and_helper_pins':pins,'source_count':100,'expected_export_count':516,
 'accepted_mathematical_prefix':242,'prospective_mathematical_prefix_if_all_checks_pass':342,
 'command_count':106,'compile_count':103,'new_audit_controls':3,'recipe':commands,
 'timing_rationale':{'accepted_static32_runtime_seconds':321.63315272800173,'previous_largest_increment_seconds_per_unit':2.281740848,
   'projected_prefix_plus100_seconds':321.63315272800173+100*2.281740848,'twice_projection_seconds':2*(321.63315272800173+100*2.281740848),
   'fixed_runtime_proposal_seconds':1200,'basis':'Round above twice measured prefix plus conservative observed per-unit growth; heterogeneous proof search may still exceed this bound. No automatic retries or relaxation.'},
 'resource_policy':{'compile_link_seconds':90,'objinfo_seconds':30,'runtime_seconds':1200,'rss_cap_bytes':2**30,'reserve_bytes':7*2**30,'sampling_seconds':0.1},
 'namespace_scope':'First96 filter available historical ordered opens; last4 preserve implicit Hol_fast/Con_leche and unchanged literal source opens. No historical complete argv/CMI/registry446 identity claim.',
 'environment_scope':'Pinned env -i wrapper, exact selected compiler/objinfo/runtime and preprocessor, build-local HOME/TMPDIR. Process samples establish observed group identity, not independent per-exec tracing.',
 'scope':c.SCOPE,
 'launch_argv':['python3','-B','verification/cloud/rebuild_hol_remaining100_v1.py','--build-dir',str(build),'--evidence','/workspace/.proof-native/hol-linux-remaining100-evidence-v1','--execute'],
 'required_before_root_launch':['independent producer/auditor source review','root exact source freeze and resource approval','exclusive proof slot and measured resource admission']}
p=C/'remaining100-linux-plan-v1.json'
with p.open('x')as f:json.dump(plan,f,indent=2,sort_keys=True);f.write('\n')
digest=hashlib.sha256(p.read_bytes()).hexdigest()
producer=C/'rebuild_hol_remaining100_v1.py';t=producer.read_text();assert t.count("PLAN_SHA = 'TO_BE_FROZEN'")==1
producer.write_text(t.replace("PLAN_SHA = 'TO_BE_FROZEN'","PLAN_SHA = '"+digest+"'"))
print(json.dumps({'plan_sha256':digest,'producer_sha256':hashlib.sha256(producer.read_bytes()).hexdigest(),'commands':len(commands),'proof_execution':False}))
