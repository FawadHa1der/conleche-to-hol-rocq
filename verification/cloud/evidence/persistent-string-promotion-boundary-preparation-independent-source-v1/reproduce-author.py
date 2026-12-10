"""Reproduce unchanged author test bodies, excluding their exclusive output writer."""
from pathlib import Path
import hashlib,json,re
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-preparation-unused')
A=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-source-v1')
I=A.parent/'persistent-string-promotion-boundary-preparation-independent-source-v1'
author=(A/'test-fictional.py').read_bytes();assert hashlib.sha256(author).hexdigest()=='556b82b08fe3ee63351ccc365a94f77af9c083ab13d2aa21958ba4fd2df0dd0d'
(I/'author-tests-final.py').open('xb').write(author)
source=(A/'prepare.py').read_bytes();assert hashlib.sha256(source).hexdigest()=='6812dc9e246a508b648ba0c420ac0aabf7a02f81a72e64cb21863808712d54ac'
cut="with(H/'fictional-results-final.json').open('xb')as f:"
assert author.decode().count(cut)==1
n={'__name__':'_independent_author_reproduction'}
exec(compile(author.decode().split(cut)[0],str(A/'test-fictional.py'),'exec'),n)
reproduced=n['result'];originalraw=(A/'fictional-results-final.json').read_bytes();assert hashlib.sha256(originalraw).hexdigest()=='87edcdbd493ad51dadc77c9ba4a53b2e061c8f6c20d2dfaec0ed2f5c677b07dc'
original=json.loads(originalraw)
def normalize(c):
    c=dict(c)
    if 'error'in c:c['error']=re.sub(r'/tmp/boundary-source-fixtures-[^/]+','/tmp/FIXTURE',c['error'])
    return c
assert [normalize(c)for c in original['cases']]==[normalize(c)for c in reproduced['cases']]
assert len(reproduced['cases'])==45
r={'schema':'persistent_string_promotion_boundary_preparation_author_reproduction_v1','source_sha256':hashlib.sha256(source).hexdigest(),'author_test_sha256':hashlib.sha256(author).hexdigest(),'author_result_sha256':hashlib.sha256(originalraw).hexdigest(),'test_bodies_executed_unchanged':True,'only_excluded_code':'exclusive author result output writer and summary print; reproduced result retained independently','case_equality':'All45 names, acceptance/refusal and diagnostics equal after temporary-directory identifier normalization','reproduced_result':reproduced,'proof_acceptance':False,'full_port_complete':False}
p=I/'author-reproduction.json';p.open('x').write(json.dumps(r,sort_keys=True,indent=2)+'\n');print(hashlib.sha256(p.read_bytes()).hexdigest())
