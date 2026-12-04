"""Repository-only source/control freeze audit; no actual launcher invocation."""
from pathlib import Path
import ast,hashlib,json
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';A=C/'evidence/persistent-string-promotion-launcher-source-review-v4';E=C/'evidence/persistent-string-promotion-launcher-independent-v4'
def H(p):
 p=Path(p);assert p.is_relative_to(R);return hashlib.sha256(p.read_bytes()).hexdigest()
freeze=A/'source-freeze.json';assert H(freeze)=='ab17d72b2a21d00a9ded140b1363bd6f4737aa5f2b14ee9bfa692040afe39211';f=json.loads(freeze.read_text());expected={str(freeze):H(freeze)}
for key in ['files','source_control_pins','preserved_earlier_candidates_and_helpers']:expected.update(f[key])
expected.update(json.loads((E/'replay-inputs.json').read_text()))
for p,h in expected.items():assert H(p)==h,p
plan=json.loads(Path(f['plan']['path']).read_text());assert plan['source_pins']==f['source_control_pins'];src=Path(f['source']['path']).read_text();pre=(A/'launcher-preamble.py').read_text();tail=(A/'launcher-tail.py').read_text();assert pre.count('PENDING_PLAN_HASH')==1;pre=pre.replace('PENDING_PLAN_HASH',f['plan']['sha256']);assert src.startswith(pre) and src.endswith(tail)
old=(C/'evidence/launch-hol-remaining100-actual-v4.py').read_text();middle=src[len(pre):-len(tail)]
def funcs(s):return {n.name:ast.get_source_segment(s,n) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
a,b=funcs(middle),funcs(old);assert len(ast.parse(middle).body)==len(a)==9
for name in ['optimization_guard','require','integer','utc','timestamp','fresh','save']:assert a[name]==b[name]
oldnative="    require(absence['members']==[] and absence['errors']==[] and absence['disappeared']==[] and len(absence['observations'])==165,'native recorded group absence incomplete')\n    require(all(row['pgrp']!=leader['pgrp'] for row in absence['observations']),'native recorded member hidden')"
oldpromotion="    require(absence['members']==[] and absence['errors']==[] and absence['disappeared']==[] and len(absence['observations'])==gate['recorded_absence_observation_count'],'694recorded absence incomplete')\n    require(all(row['pgrp'] not in {leader['pgrp'] for leader in leaders} for row in absence['observations']),'694recorded member hidden')"
for name,oldblock,newblock in [('failed_native',oldnative,'    validate_absence(absence,[leader],165)'),('failed_promotion',oldpromotion,"    validate_absence(absence,leaders,gate['recorded_absence_observation_count'])")]:
 assert b[name].count('contract.RUNNER_SHA')==1 and b[name].count(oldblock)==1
 assert a[name]==b[name].replace('contract.RUNNER_SHA','RUNNER_SHA').replace(oldblock,newblock)
recipe=json.loads(Path(plan['recipe']['path']).read_text());request=(json.dumps(recipe['outer_request_expected'],indent=2,sort_keys=True)+'\n').encode();assert hashlib.sha256(request).hexdigest()==plan['expected_request_sha256']=='6e58dc6ba460f6b4997e54a045a6d812771580b93c1c471a4d54f77059d29a91';assert plan['command_argv']==recipe['command_argv'];assert plan['resource_contract']==recipe['resource_contract']
assert plan['build']==recipe['outer_request_expected']['build']=='/workspace/.proof-native/linux-persistent-string-promotion-v2';assert plan['partial_certificate_sha256']==recipe['partial_certificate_sha256']=='66f46c735d8d13b1565851f8d26a5ce6fa25e976f2dcf450d5b5e37cc2102ec3'
for p,h in expected.items():assert H(p)==h,p
(E/'checked-inputs.json').write_text(json.dumps(expected,indent=2,sort_keys=True)+'\n')
(E/'fragment-check-attempts.json').write_text(json.dumps({'schema':'independent_source_fragment_check_attempts_v1','failed_diagnostic_assertions':2,'cause':'Initial diagnostic assertions wrongly assumed an unsubstituted author preamble and a byte-identical inherited middle.','resolution':'Verified exactly one plan-placeholder replacement, unchanged preamble/tail, seven unchanged inherited functions and two functions changed only by RUNNER_SHA rebinding and explicit stronger raw absence validation.','candidate_failure':False,'proof_failure':False,'proof_tools_executed':False,'full_port_complete':False},indent=2,sort_keys=True)+'\n')
(E/'source-audit.json').write_text(json.dumps({'schema':'persistent_string_promotion_outer_v4_independent_source_audit_v1','checked_repository_files':len(expected),'before_after_equal':True,'author_freeze_members':len(f['files']),'exact_fragment_derivation_checked':True,'source_sha256':H(f['source']['path']),'plan_sha256':H(f['plan']['path']),'expected_request_sha256':plan['expected_request_sha256'],'original583_origin_unchanged':True,'resource_contract_unchanged':True,'actual_preflight':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False},indent=2,sort_keys=True)+'\n')
print(json.dumps({'independent_bound_files':len(expected),'source_sha256':H(f['source']['path']),'plan_sha256':H(f['plan']['path']),'source_audit_passed':True}))
