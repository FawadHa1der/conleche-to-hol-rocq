"""Pin the exact retained historical post result; source metadata only."""
import hashlib,json
from pathlib import Path
H=Path(__file__).parent;E=H.parent.parent
def sha(raw):return hashlib.sha256(raw).hexdigest()
raw=(H/'fixed-policy-v2.json').read_bytes();assert sha(raw)=='e1c16fc6c5b56ec9354fb255f3c7a4d1bc155e8030bf784f17b4eb573fce6c26';policy=json.loads(raw)
path=E/'hol-remaining100-completed-audit-post-capture-actual-v1/validator-result.json';raw=path.read_bytes();assert len(raw)==6310 and sha(raw)=='a2cf6cad1f91908104ee8d43ad27fb2a245491eccb5b8380c2a77ac5e8d24ac6';result=json.loads(raw)
policy['fixed_post_replay']['expected_result']={'path':str(path),'sha256':sha(raw)}
policy['fixed_post_replay']['expected_result_canonical_sha256']=sha(json.dumps(result,sort_keys=True,separators=(',',':'),allow_nan=False).encode())
policy['provider_budget']['max_metadata_result_bytes']=65536
policy['provider_budget']['max_retained_metadata_exports']=8
policy['provider_budget']['prepared_context_reference_overhead_is_external_phase_obligation_bytes']=1179744
raw=(json.dumps(policy,indent=2,sort_keys=True)+'\n').encode();target=H/'fixed-policy-v3.json'
with target.open('xb')as out:out.write(raw)
print(json.dumps({'path':str(target),'sha256':sha(raw),'bytes':len(raw),'expected_result_canonical_sha256':policy['fixed_post_replay']['expected_result_canonical_sha256'],'full_port_complete':False},sort_keys=True))
