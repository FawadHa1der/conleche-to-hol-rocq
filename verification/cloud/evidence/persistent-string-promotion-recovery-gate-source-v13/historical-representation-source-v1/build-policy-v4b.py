"""Bound exact map comparison and finite metadata observations, source only."""
import hashlib,json
from pathlib import Path
H=Path(__file__).parent;E=H.parent.parent
raw=(H/'fixed-policy-v3.json').read_bytes();assert hashlib.sha256(raw).hexdigest()=='dc7b252af3f6ac806d88fc4dab8b9d67989a36c4ed0942001db8dcc2d4ce5e94';policy=json.loads(raw)
cp=E/'hol-remaining100-completed-audit-post-capture-binding-v1/capture-plan.json';raw=cp.read_bytes();assert len(raw)<=16*2**20 and hashlib.sha256(raw).hexdigest()=='4785b329cbdad33a4a4799bbb4ae3dbda1da650a8b2c74481661fea561343b42'
mapping=json.loads(raw)['input_refs'];mapping[str(cp)]='4785b329cbdad33a4a4799bbb4ae3dbda1da650a8b2c74481661fea561343b42'
review={'path':str(cp.parent/'root-capture-plan-review.json'),'sha256':'d2be890595737e827aeddc1894ab405a9c67ab687f2b91f473dc9aef5c765eee'}
mapping[review['path']]=review['sha256'];policy['fixed_post_replay']['capture_plan_review']=review
obs=policy['fixed_post_replay']['root_observation'];assert obs['path']not in mapping;mapping[obs['path']]=obs['sha256']
assert len(mapping)==1163 and hashlib.sha256(json.dumps(mapping,sort_keys=True,separators=(',',':')).encode()).hexdigest()==policy['fixed_post_replay']['logical_captured_map_canonical_sha256']
policy['fixed_post_replay']['capture_plan']={'path':str(cp),'sha256':'4785b329cbdad33a4a4799bbb4ae3dbda1da650a8b2c74481661fea561343b42'}
policy['provider_budget']['max_metadata_result_bytes']=131072
policy['provider_budget']['max_accounting_exports']=128
policy['provider_budget']['max_accounting_export_owned_bytes']=8192
raw=(json.dumps(policy,indent=2,sort_keys=True)+'\n').encode();target=H/'fixed-policy-v4.json'
with target.open('xb')as out:out.write(raw)
print(json.dumps({'path':str(target),'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'full_port_complete':False},sort_keys=True))
