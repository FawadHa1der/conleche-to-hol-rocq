"""Resolve actual source-clearance metadata to held issuer bytes; never run issuer."""
import hashlib,json
from pathlib import Path
O=Path(__file__).parent.resolve();p=O/'build.draft03.py';b=p.read_bytes();assert hashlib.sha256(b).hexdigest()=='f8d1dbbc4c65b3833eb0bbd203f33b3e5427733c5d127ea752fb4658b8d20ab2'
n={'__name__':'_source_only_actual_issuer_resolution'};exec(compile(b,str(p),'exec'),n)
mapping=json.loads((O/'pending-metadata.json').read_bytes())['input_refs'];parameters={'schema':'promotion_v13_retry_issuer_review_parameters_v1','capture_root':{'path':n['REVIEW'],'sha256':'be96850c3850a5c91b6bf8fa8e3a14902fa175f8cd78e0134679fde1de6ef5df'},'capture_peer':{'path':n['D']+'/capture-concrete-independent-v1/review.json','sha256':'71263820c49e48ad42c427a972a4cbe401c437a8336d7e1f37f7d7f3cf7f6132'},**n['FALSE']}
for key in ('capture_root','capture_peer'):
 v=parameters[key];assert v['path']not in mapping;mapping[v['path']]=v['sha256']
metadata={}
for path,h in mapping.items():
 with Path(path).open('rb')as f:raw=f.read(16*2**20+1)
 assert len(raw)<=16*2**20 and hashlib.sha256(raw).hexdigest()==h;metadata[path]=raw
candidate,report=n['resolve_review'](parameters,metadata)
assert candidate==(O/'issue-request.pending.py').read_bytes()and report['checked_source_metadata']==dict(sorted(mapping.items()))
outputs={}
for name,raw in [('review-resolution.parameters.json',n['encode'](parameters)),('parameters.resolved.json',n['encode'](report['parameters'])),('resolved-source-generation.json',n['encode'](report)),('issue-request.held.py',candidate)]:
 p=O/name
 with p.open('xb')as f:f.write(raw)
 outputs[name]={'path':str(p),'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)}
print(json.dumps({'outputs':outputs,'metadata_count':len(mapping),'candidate_sha256':hashlib.sha256(candidate).hexdigest(),'actual_root_review_sha256':parameters['capture_root']['sha256'],'issuer_imported_or_executed':False,'actual_target_writes':False},sort_keys=True))
