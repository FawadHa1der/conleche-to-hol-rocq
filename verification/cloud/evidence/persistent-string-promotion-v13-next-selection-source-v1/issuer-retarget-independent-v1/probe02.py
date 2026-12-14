"""Pure in-memory peer/input alias probe; never import or execute an issuer."""
import hashlib,json
from pathlib import Path
O=Path(__file__).parent;P=O.parent/'issuer-retarget-source-v1'
checked={}
def read(p,h=None):
 b=Path(p).read_bytes();s=hashlib.sha256(b).hexdigest();assert h is None or s==h
 assert len(b)<=16*2**20;checked[str(p)]=s;return b
raw=read(P/'build.draft02.py','40af8bdb9b4eda3249208b741c9f842649c81e702e6e133bae8a355e64288b41')
n={'__name__':'_independent_pure_issuer_probe'};exec(compile(raw,str(P/'build.draft02.py'),'exec'),n)
manifest=json.loads(read(P/'pending-metadata.json'))
metadata={p:read(p,h)for p,h in manifest['input_refs'].items()}
files,report=n['build_pending'](metadata)
assert hashlib.sha256(files['issuer_source']).hexdigest()=='5cac0fe823ab1345f7a27df315d1d77719a7ab2b76edba64ae4de7a5d92eb93b'
def enc(v):return(json.dumps(v,sort_keys=True,indent=2)+'\n').encode()
def ref(p,b):return {'path':p,'sha256':hashlib.sha256(b).hexdigest()}
out=[]
for p,h in report['separate_required_runtime_data_inputs'].items():
 peer={'source_review_passed':True,'blocking_findings':[],'proposed_runtime_checked_files':report['runtime_checked_files'],**n['FALSE']}
 pb=enc(peer);pr=ref(p,pb)
 root={'issuer':'root','source_review_passed':True,'blocking_findings':[],'independent_source_review':pr,'source':report['pending_control_parameters']['descriptors']['source'],'command_template':report['pending_control_parameters']['descriptors']['command_template'],'checked_files':report['runtime_checked_files'],'separate_required_runtime_data_inputs':report['separate_required_runtime_data_inputs'],**n['FALSE']}
 rb=enc(root);rr=ref(n['REVIEW'],rb);mm=dict(metadata);mm[p]=pb;mm[rr['path']]=rb
 parameters={'schema':'promotion_v13_retry_issuer_review_parameters_v1','capture_root':rr,'capture_peer':pr,**n['FALSE']}
 candidate,resolved=n['resolve_review'](parameters,mm)
 assert candidate==files['issuer_source']and pr['sha256']!=h
 out.append({'aliased_peer_path':p,'declared_data_sha256':h,'fictional_peer_sha256':pr['sha256'],'same_path_different_hash_accepted':True,'issuer_candidate_unchanged':True})
result={'schema':'promotion_v13_retry_issuer02_declared_input_alias_probe_v1','selected_source':{'path':str(P/'build.draft02.py'),'sha256':checked[str(P/'build.draft02.py')]},'checked_files':checked,'findings':out,'actual_root_clearance_used':False,'fictional_authority_only_in_memory':True,'issuer_imported_or_executed':False,'actual_target_writes':False,'scope':'Source metadata consistency gap only; no actual request/provider/proof execution demonstrated.','execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
b=enc(result)
with(O/'probe02.json').open('xb')as f:f.write(b)
print(json.dumps({'report_sha256':hashlib.sha256(b).hexdigest(),'accepted_conflicting_aliases':len(out),'issuer_imported_or_executed':False,'full_port_complete':False},sort_keys=True))
