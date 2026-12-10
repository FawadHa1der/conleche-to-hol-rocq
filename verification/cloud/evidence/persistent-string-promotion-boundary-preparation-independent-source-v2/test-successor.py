"""Independent narrow successor checks; fictional metadata only, no actual capture."""
import ast,hashlib,json,re
from pathlib import Path
E=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence');A=E/'persistent-string-promotion-boundary-preparation-source-v1';B=E/'persistent-string-promotion-boundary-preparation-source-v2';I=E/'persistent-string-promotion-boundary-preparation-independent-source-v2'
def read(p,d):
 b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==d;return b
old=read(A/'prepare.py','6812dc9e246a508b648ba0c420ac0aabf7a02f81a72e64cb21863808712d54ac');new=read(B/'prepare.py','abe2a23f09e92eaec8ee745ecf2c07c2040fde81b517ea5c5b389df86595149e')
ns={'__name__':'_independent_v2_source'};exec(compile(new,str(B/'prepare.py'),'exec'),ns)
prior={'__name__':'_prior_source'};exec(compile(old,str(A/'prepare.py'),'exec'),prior)
cases=[]
def check(name,condition):assert condition,name;cases.append({'name':name,'passed':True})
check('only intended eight module assignments changed',sum(ast.dump(x)!=ast.dump(y)for x,y in zip(ast.parse(old).body,ast.parse(new).body))==8)
check('all25 executable function and class definitions identical',[ast.dump(n)for n in ast.parse(old).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))]==[ast.dump(n)for n in ast.parse(new).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))])
check('corrected selected count and total', (ns['EXPECTED_FILES'],ns['EXPECTED_BYTES'])==(2833,1330047874))
check('all caps unchanged',(ns['MAX_FILES'],ns['MAX_LEAF'],ns['MAX_TOTAL'])==(8192,268435456,2147483648))
check('fixed history destination unchanged',ns['DEST']==prior['DEST'])
check('full materializer and root clearance unchanged',all(ns[k]==prior[k]for k in ('MATERIALIZER','MATERIALIZER_SHA','MATERIALIZER_REVIEW','MATERIALIZER_REVIEW_SHA')))
check('only corrected binding path and digest selected',str(ns['BINDING'])==str(E/'persistent-string-promotion-boundary-selection-v3/boundary-bindings.draft.json')and ns['BINDING_SHA']=='da391aa7efbc0951cfa1f022ed60fa5fda9884b92cf782917e6b97352a5e3655')
check('exclusive new attempt and request preserve V1 failure',ns['ATTEMPT']!=prior['ATTEMPT']and ns['REQUEST']!=prior['REQUEST']and ns['RUNNER_REVIEW']!=prior['RUNNER_REVIEW'])
check('all closed schemas unchanged',all(ns[k]==prior[k]for k in ('BINDING_FIELDS','PREPARATION_FIELDS','REQUEST_FIELDS')))
cmd=json.loads(read(B/'command-template.json','c91ed3c5c1d4d03373195e6d8fca79a5d19cedce9649bd1086a60dd3789311f7'))
req=json.loads(read(B/'root-request-template.json','6cb15593231ffeb87bcbe95fd851d6c3b39b98da928fa6fa8e97f8ccef62db2c'))
terminal=json.loads(read(B/'terminal-collection-contract.json','35c76c8471cfb9307dfc4a3982e9f2a281f3adb667648be8cbd705e3a3582550'))
check('new command exact9 args and last-null root request SHA',len(cmd['argv'])==9 and cmd['argv'][5:8]==[str(ns['SELF']),hashlib.sha256(new).hexdigest(),hashlib.sha256(new).hexdigest()]and cmd['argv'][8]is None)
check('unchanged exact isolated source guard',cmd['argv'][:4]==[ns['PYTHON'],'-I','-B','-c']and cmd['argv'][4].encode()==read(B/'exact-source-dispatch-guard.py.txt','3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694'))
check('root request closed10 and late bound',set(req)==set(ns['REQUEST_FIELDS'].split())and req['issued_utc']is None and req['runner_root_source_review']['sha256']is None)
check('request fixes corrected metadata descriptor',req['binding']=={'path':str(ns['BINDING']),'sha256':ns['BINDING_SHA']}and req['source']=={'path':str(ns['SELF']),'sha256':hashlib.sha256(new).hexdigest()})
check('complete collection moves to V2 without schema weakening',terminal['collection_path']==str(E/'persistent-string-promotion-boundary-preparation-root-launch-v2/tool-terminal-collection.json')and len(terminal['collection_fields'])==11 and len(terminal['successful_outcome_fields'])==20 and terminal['terminal_exit_code_required']==0)
check('all template and terminal authority remains inert',all(row[k]is False for row in (cmd,terminal)for k in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'))and req['proof_acceptance']is False and req['full_port_complete']is False)
# Fake metadata only: no listed path is opened or hashed.
base=str(ns['ROOT']/'fictional-v2-');pins={base+str(i):'a'*64 for i in range(2833)};sizes={p:400000 for p in pins};sizes[next(iter(sizes))]+=1330047874-sum(sizes.values());visited=[]
def fake_inspect(p,d):visited.append(str(p));return {'path':str(p),'expected_sha256':d,'identity':{'size':sizes[str(p)]},'ancestors':{}}
ns['inspect_leaf']=fake_inspect
result,total=ns['preflight'](pins);check('all2833 fictional labels consumed with corrected exact total',len(visited)==len(result)==2833 and total==1330047874)
for name,bad in [('old2808 domain',dict(list(pins.items())[:2808])),('one missing new leaf',dict(list(pins.items())[:-1])),('one extra new leaf',{**pins: None} if False else {**pins,base+'extra':'a'*64})]:
 visited.clear()
 try:ns['preflight'](bad)
 except ValueError:check(name+' refused before leaf metadata',not visited)
 else:raise AssertionError(name)
# Wrong total at correct count fails independently of existing old cap/code diagnostics.
sizes[next(iter(sizes))]-=8696573
try:ns['preflight'](pins)
except ValueError as error:check('old total at new count refused','exact selected input byte census'in str(error))
else:raise AssertionError('old total accepted')
v3=read(ns['MATERIALIZER'],ns['MATERIALIZER_SHA'])
try:ns['full_prepare'](v3,{},{})
except ValueError as error:check('exact frozen full V3 rejects empty fictional binding','finite root boundary bindings: exact fields'in str(error))
else:raise AssertionError('empty binding accepted')
# Reproduce all final author cases, excluding only their preexisting result writer.
author=read(B/'test-fictional.py','75f635be948a04cd146c2fee1ecd9f0355edd19faf080f675ad888cf26fa5b1b');cut="with(H/'fictional-results-final.json').open('xb')as f:";assert author.decode().count(cut)==1
n={'__name__':'_author_v2_reproduction'};exec(compile(author.decode().split(cut)[0],str(B/'test-fictional.py'),'exec'),n)
expected=json.loads(read(B/'fictional-results-final.json','ecf7880ddf168b39236cf00347d1115754b163901eb6c1806269651cbd4881b4'))
def norm(c):
 c=dict(c)
 if 'error'in c:c['error']=re.sub(r'/tmp/boundary-source-fixtures-[^/]+','/tmp/FIXTURE',c['error'])
 return c
assert [norm(c)for c in n['result']['cases']]==[norm(c)for c in expected['cases']]and expected['total']==45
r={'schema':'persistent_string_promotion_boundary_preparation_independent_v2_checks_v1','source_sha256':hashlib.sha256(new).hexdigest(),'independent_case_count':len(cases),'cases':cases,'reproduced_author_case_count':45,'reproduced_author_result':n['result'],'actual_binding_read':False,'actual_payload_read':False,'actual_preparation_accepted':False,'proof_acceptance':False,'full_port_complete':False}
p=I/'successor-checks.json';p.open('x').write(json.dumps(r,sort_keys=True,indent=2)+'\n');print(json.dumps({'independent':len(cases),'reproduced':45,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}))
