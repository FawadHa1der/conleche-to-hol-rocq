"""Reproduce frozen author SOURCE tests, omitting only exclusive result-file writers."""
import hashlib,json,re
from pathlib import Path
E=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence');A=E/'persistent-string-promotion-boundary-preparation-source-v3';I=E/'persistent-string-promotion-boundary-preparation-independent-source-v3'
def read(p,d):
 b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==d;return b
read(A/'prepare.py','b12244a4741754dbd3a8951d2af63b61f8b56832c55fb5428c16041f1ebc5046')
results=[]
for script,digest,cut,result_name,result_sha in [('test-fictional.py','fb1c2a50a37551d267c800257fdb7441f64516a6c69dd23c9e5ccc1d09d3410e',"with(H/'fictional-results-final.json').open('xb')as f:",'fictional-results-final.json','06934ca7be2613e4fb802ec247bbf27bda27bce76ed1751ed98b6224038f511b'),('test-conservation.py','465128c5e97919ca536c4d0531f20fd9b0cb7e736186835d25c4c862c3c16291',"with(H/'conservation-test-results.json').open('x') as f:",'conservation-test-results.json','ad0841259e562e654270e982e435e676827f0c68972ff13b8d389850bab61bf1')]:
 raw=read(A/script,digest).decode();assert raw.count(cut)==1;scope={'__name__':'_independent_author_reproduction'};exec(compile(raw.split(cut)[0],str(A/script),'exec'),scope)
 reproduced=scope['result'];expected=json.loads(read(A/result_name,result_sha))
 def normalized(value):return re.sub(r'/tmp/boundary-source-fixtures-[^/\\\"]+','/tmp/FIXTURE',json.dumps(value,sort_keys=True))
 assert normalized(reproduced)==normalized(expected)
 results.append({'script':{'path':str(A/script),'sha256':digest},'expected_result_sha256':result_sha,'reproduced_case_count':reproduced['total'],'test_body_unchanged':True,'excluded_code':'existing exclusive author result writer and final print only','comparison':'complete result equality after disposable temporary-directory name normalization','reproduced_result':reproduced})
assert [r['reproduced_case_count']for r in results]==[45,55]
o={'schema':'persistent_string_promotion_capture_v3_author_test_reproduction_v1','results':results,'total_reproduced_cases':100,'actual_binding_or_payload_read':False,'actual_preparation_accepted':False,'proof_acceptance':False,'full_port_complete':False}
p=I/'author-reproduction.json';p.open('x').write(json.dumps(o,sort_keys=True,indent=2)+'\n');print(json.dumps({'reproduced':100,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}))
