"""Narrow pure resolution using actual capture reviews; never execute issuer."""
import hashlib,json
from pathlib import Path
O=Path(__file__).parent;P=O.parent/'issuer-retarget-source-v1';C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');D=C/'evidence/persistent-string-promotion-boundary-selection-v11-draft'
checked={};checks=[]
def read(p,h=None):
 b=Path(p).read_bytes();s=hashlib.sha256(b).hexdigest();assert len(b)<=16*2**20 and(h is None or s==h)
 checked[str(p)]=s;return b
def check(label,v):
 assert v,label
 checks.append(label)
def ref(p,h):return {'path':str(p),'sha256':h}
source=ref(P/'build.draft03.py','f8d1dbbc4c65b3833eb0bbd203f33b3e5427733c5d127ea752fb4658b8d20ab2')
raw=read(source['path'],source['sha256']);n={'__name__':'_independent_actual_review_resolution'};exec(compile(raw,source['path'],'exec'),n)
prior=json.loads(read(O/'review.json','0f5d89167c6b603785b16d5d271d068e1143e521c65a8cfd9e529d190f16761f'))
check('selected source has passed independent source checks',prior['source_review_passed']is True and prior['selected_source']==source and prior['both_02_conflicting_input_aliases_rejected']is True)
inventory=json.loads(read(P/'pending-metadata.json'));metadata={p:read(p,h)for p,h in inventory['input_refs'].items()}
rr=ref(C/'persistent-string-promotion-boundary-preparation-root-source-review-v10.json','be96850c3850a5c91b6bf8fa8e3a14902fa175f8cd78e0134679fde1de6ef5df')
pr=ref(D/'capture-concrete-independent-v1/review.json','71263820c49e48ad42c427a972a4cbe401c437a8336d7e1f37f7d7f3cf7f6132')
metadata[rr['path']]=read(rr['path'],rr['sha256']);metadata[pr['path']]=read(pr['path'],pr['sha256'])
params={'schema':'promotion_v13_retry_issuer_review_parameters_v1','capture_root':rr,'capture_peer':pr,**n['FALSE']}
candidate,resolved=n['resolve_review'](params,metadata)
expected=read(P/'issue-request.pending.py','5cac0fe823ab1345f7a27df315d1d77719a7ab2b76edba64ae4de7a5d92eb93b')
check('actual review resolution leaves every issuer byte unchanged',candidate==expected and len(candidate)==resolved['candidate_bytes']==3546)
check('actual root and peer exact joins',resolved['capture_root_source_review']==rr and resolved['capture_independent_source_review']==pr)
check('actual mandatory late dispatch hash',resolved['mandatory_dispatch_review_sha256']==rr['sha256']and resolved['parameters']['descriptors']['root_source_review']==rr)
expected_reads=dict(inventory['input_refs']);expected_reads[rr['path']]=rr['sha256'];expected_reads[pr['path']]=pr['sha256']
check('actual resolution reads exactly22 plus actual root and peer',resolved['checked_source_metadata']==dict(sorted(expected_reads.items()))and len(expected_reads)==24)
root=json.loads(metadata[rr['path']]);peer=json.loads(metadata[pr['path']])
check('ten current runtime source pins fully agree',root['checked_files']==peer['proposed_runtime_checked_files']and len(root['checked_files'])==10)
check('two actual data paths remain separate unread metadata',root['separate_required_runtime_data_inputs']=={str(D/'boundary-bindings.draft.json'):'77419c40ae666bcf0864a5d138fe36d1bae08aa4ea6b9ba9f1bb8b0e89796011',str(D/'history-selection.json'):'856f935f25a1df8543a539df8fb6598a661847c9a7f25d5e9b51be06ba18caa7'}and not(set(root['separate_required_runtime_data_inputs'])&set(expected_reads)))
check('actual source reviews grant no operation/proof authority',all(record[k]is False for record in(root,peer)for k in n['FALSE']))
check('six literal changes and all predicates preserved',len(resolved['conservation']['exact_literal_changes'])==6 and all(x['count']==1 for x in resolved['conservation']['exact_literal_changes'])and resolved['conservation']['unchanged_definitions']==['read','save']and resolved['conservation']['all_other_module_AST_unchanged']is resolved['conservation']['raw_resource_terminal_request_and_acceptance_predicates_unchanged']is True)
for key in [*n['FALSE'],'issuer_imported_or_executed','actual_request_issued','actual_target_writes','runtime_admission']:check('actual resolution false authority '+key,resolved[key]is False)
result={'schema':'promotion_v13_retry_issuer_actual_resolution_independent_review_v1','source_review_passed':True,'actual_review_resolution_passed':True,'blocking_findings':[],'selected_source':source,'resolution_parameters':params,'pure_resolution_report':resolved,'checked_files':dict(sorted(checked.items())),'checks':checks,'check_count':len(checks),'candidate_unchanged_sha256':hashlib.sha256(candidate).hexdigest(),'issuer_imported_or_executed':False,'root_request_issued':False,'actual_target_writes':False,'selected_payloads_read_or_statted':False,'runtime_admission':False,**n['FALSE']}
b=(json.dumps(result,sort_keys=True,indent=2)+'\n').encode()
with(O/'actual-resolution-review.json').open('xb')as f:f.write(b)
print(json.dumps({'review_sha256':hashlib.sha256(b).hexdigest(),'checks':len(checks),'actual_review_resolution_passed':True,'issuer_imported_or_executed':False,'full_port_complete':False},sort_keys=True))
