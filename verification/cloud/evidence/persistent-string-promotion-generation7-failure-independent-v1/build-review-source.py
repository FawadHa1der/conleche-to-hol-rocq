"""Specialize the retained G6 metadata reviewer for exact observed G7 failure."""
from pathlib import Path
import ast,hashlib,json,re
O=Path(__file__).parent;E=O.parent;old=E/'persistent-string-promotion-generation6-failure-independent-v1/review-failure-v2.py';s=old.read_text();a=json.loads((O/'anchor-inspection.json').read_text());changes=[]
mapping={
 'linux-persistent-string-promotion-v6':'linux-persistent-string-promotion-v7',
 'persistent-string-promotion-generation6-failure-independent-v1':'persistent-string-promotion-generation7-failure-independent-v1',
 'persistent-string-promotion-gate-materialization-root-launch-v6':'persistent-string-promotion-gate-materialization-root-launch-v8',
 'persistent-string-promotion-actual-launch-v6':'persistent-string-promotion-actual-launch-v7',
 '20261211T032913-6120320c20b44887bc618da1bdda1340':'20261211T065155-52d073415e364464aa95e3f3012abf8b',
 'persistent-string-promotion-v6.log':'persistent-string-promotion-v7.log',
 'persistent-string-promotion-launch-candidate-v6.json':'persistent-string-promotion-launch-candidate-v7.json',
 '6cb5364ce529e1e9ecb998cbc873891d7785840c0b01355c05faa38cf6d21ca1':a['candidate_sha256'],
 'persistent-string-promotion-recovery-gate-source-v11':'persistent-string-promotion-recovery-gate-source-v12',
 '9ba19598bf58b01a1821e2e7848db6d96f6cdd03a782589e48074c811920ed1b':'c2f3f443a146087d39b34ee2dcc17a02c48c9fc30921effd36815870c885ed42',
 'e4be7f068e6f13bebb742edfb900c18d36864eeca0fbd31e780c1d93cde9c3ab':a['collection_sha256'],
 '70628':'48634','fcfa63':a['start_chunk'],
 '231228151122baf6fb4792453233ea91e90af2917bc48cb0940e5fc95496cc6d':'b3378934d15e47b1a3a881c94915362409e58158be1f51b859b5bd7496d17a5b',
 "check(len(polls)==6,'all six actual poll returns');chunks=['56550b','3783ba','f9ae8f','a367fe','53318d','8aa122']":"check(len(polls)==4,'all four actual poll returns');chunks="+repr(a['poll_chunks']),
 'if i<5:check':'if i<3:check',
 'e9e13286f18007fef4924c9684c87640784eaa9fe759ebab7076c396d12e6738':a['identity_sha256'],
 'd1efcdb601637fba92cb0c8bd2910233e557a041ac4f7b560101fa912e27db40':a['result_sha256'],
 'AguaLArenaPoolCopy0':'AguaLArenaNameStringPromotionPreparation',
 "v['status']=='resource_stopped'and type(v['exit_code'])is int and v['exit_code']==-15 and v['failure']=='RuntimeError: wall time cap'":"v['status']=='command_failed'and type(v['exit_code'])is int and v['exit_code']==1 and v['failure']=='RuntimeError: nonzero command exit'",
 'exact timeout failure':'exact nonzero syntax failure',
 '7514f8eea667cc6a709c51f2daae7c619f49ee48e823fe11e16a7d7400a121f4':a['failed_receipt_sha256'],
 'exact failed receipt7514':'exact failed receipt2d85',
 "and 300<=failure['elapsed_seconds']<301,'exact300second ordinary policy stopped'":"and 0<failure['elapsed_seconds']<1,'unchanged300second policy; prompt syntax failure'",
 '51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d':'a7debe5c5dd6c16bbbd344cb089bb72ce6bd52c17e6045a00dec6a70964f0f4e',
 'failed command declared exact repaired Pool source':'failed command declared exact pinned Preparation source',
 "check(raw(F/'command.log')==b'','empty failed compiler log')":"check(raw(F/'command.log')=="+repr(a['failed_log'].encode())+",'exact syntax error log')",
 "check(len(samples)==2873,'exact2873 retained failure samples')":"check(len(samples)==6,'exact6 retained failure samples')",
 '854339584':'455593984','28004646912':'27858124800',
 "check(failure['stop_action']==[{'pid':failure['leader']['pid'],'signal':15,'start_ticks':failure['leader']['start_ticks']}],'exact recorded SIGTERM owned leader stop')":"check('stop_action'not in failure,'no resource stop action on syntax failure')",
 "failure['stop_action']":"failure.get('stop_action',[])","'failure_exit_code':-15":"'failure_exit_code':1",
 'persistent-string-promotion-boundary-bindings-v6':'persistent-string-promotion-boundary-bindings-v7',
 'f4ff46595461716b672b384ed4ebd099d2f0425e1ada183411a64e0c637f477f':'a7e86a942bd95309e02c330f6e582288865d738ddcb340b30abd840887b01dab',
 'accepted history f4ff':'accepted history a7e8',
 "len(history['jobs'])==7":"len(history['jobs'])==11",
 'accepted prior7/467/42 vector sizes':'accepted prior11/585/59 vector sizes',
 '[132230,132229,132228,132226,599]':'[166347,166346,166345,166343,599]',
 '[132233]':'[166363]','producer132233':'producer166363',
 "'job_count_with_new_failure':8":"'job_count_with_new_failure':12",
 'generation6':'generation7'}
for before,after in mapping.items():
 assert before in s,before;changes.append({'before':before,'after':after,'occurrences':s.count(before)});s=s.replace(before,after)
numbers={'689':'692','112':'115','115':'118','114':'117','113':'116','690':'693','582':'703','467':'585','42':'59'}
s=re.sub(r'\b(?:'+'|'.join(numbers)+r')\b',lambda m:numbers[m.group()],s)
for before,after in [('exact689','exact692'),('complete689','complete692'),('reused112','reused115'),('exact115','exact118'),('all115','all118'),('new582','new703')]:s=s.replace(before,after)
s=s.replace("'leader':leader,'inputs':v['inputs']","'leader':leader,'elapsed_seconds':v['elapsed_seconds'],'policy':v['policy'],'sampled_peak_group_rss_bytes':v['sampled_peak_group_rss_bytes'],'minimum_headroom_bytes':v['minimum_headroom_bytes'],'failure':v.get('failure'),'inputs':v['inputs']")
ast.parse(s)
out=O/'review-failure.py';out.open('x').write(s)
derivation={'baseline':{'path':str(old),'sha256':hashlib.sha256(old.read_bytes()).hexdigest()},'anchor_inspection':{'path':str(O/'anchor-inspection.json'),'sha256':hashlib.sha256((O/'anchor-inspection.json').read_bytes()).hexdigest()},'output_sha256':hashlib.sha256(s.encode()).hexdigest(),'literal_changes':changes,'simultaneous_count_changes':numbers,'new_failure_kind':'ordinary compiler syntax error exit1; no resource stop','initial_generation_refusal':'An in-memory first specialization expected a descriptive label before the numerical substitution changed it. It wrote no reviewer source or review results. Exact failed tool return retained.','source_generation_only':True,'proof_acceptance':False,'full_port_complete':False}
(O/'source-derivation.json').open('x').write(json.dumps(derivation,sort_keys=True,indent=2)+'\n')
print(json.dumps({'source_sha256':derivation['output_sha256'],'source_generation_only':True},sort_keys=True))
