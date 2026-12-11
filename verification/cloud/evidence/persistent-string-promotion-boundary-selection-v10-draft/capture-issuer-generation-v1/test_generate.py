"""Finite concrete issuer derivation checks; candidate is only parsed, never run."""
import ast,copy,hashlib,json,sys
from pathlib import Path
O=Path(__file__).parent;checks=[];checked={}
def ck(label,value):
 if not value:raise AssertionError(label)
 checks.append(label)
def read(p,h=None):
 p=Path(p);b=p.read_bytes();s=hashlib.sha256(b).hexdigest();ck('exact bounded metadata '+str(p),len(b)<=16*2**20 and(h is None or h==s));checked[str(p)]=s;return b
def enc(v):return(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def refuse(label,call):
 try:call()
 except(ValueError,KeyError,TypeError,AssertionError):checks.append(label);return
 raise AssertionError('accepted forbidden mutation '+label)
ck('isolated bytecode-free test',bool(sys.flags.isolated and sys.dont_write_bytecode))
report=json.loads(read(O/'source-generation.json','f095d24cff247dca6ebdca9b6c2f95595d6acf7b36f793f008dbfeb423343441'))
metadata={p:read(p,h)for p,h in report['checked_source_metadata'].items()}
source=read(O/'generate.py');scope={'__name__':'_pure_issuer_generation_test','__file__':str(O/'generate.py')};exec(compile(source,str(O/'generate.py'),'exec'),scope)
candidate,derived=scope['derive'](metadata)
ck('identical complete derivation report',enc(derived)==enc(report))
ck('identical candidate bytes',candidate==read(O/'issue-request.held.py','90a6a3fcc5ab86762928af4f8944381f5f4782e12da831bf7ac52c78f5a13396'))
baseline=metadata[scope['FIXED']['baseline']['path']]
manual={
 'persistent-string-promotion-boundary-preparation-source-v8':'persistent-string-promotion-boundary-preparation-source-v9',
 'persistent-string-promotion-boundary-preparation-root-launch-v9':'persistent-string-promotion-boundary-preparation-root-launch-v10',
 'persistent-string-promotion-boundary-preparation-root-source-review-v8.json':'persistent-string-promotion-boundary-preparation-root-source-review-v9.json',
 'persistent-string-promotion-boundary-preparation-root-disposition-v9.json':'persistent-string-promotion-boundary-preparation-root-disposition-v10.json',
 'persistent-string-promotion-boundary-preparation-v9':'persistent-string-promotion-boundary-preparation-v10',
 'persistent-string-promotion-boundary-bindings-v7':'persistent-string-promotion-boundary-bindings-v10'}
expected=baseline
for old,new in manual.items():
 ck('independent single baseline literal '+old,baseline.count(repr(old).encode())==1)
 expected=expected.replace(repr(old).encode(),repr(new).encode(),1)
ck('independent entire bytewise six-literal derivation',candidate==expected)
ck('exact resource gate retained',b"assert min(mem['MemAvailable'],limit-used)>=11*2**30 and disk>=4*2**30"in candidate)
ck('explicit reviewed SHA remains mandatory CLI argument',b"p.add_argument('--root-source-review-sha256',required=True)"in candidate and report['capture_root_source_review']['sha256'].encode()not in candidate)
ck('request fills root hash only after source checks',b"template['runner_root_source_review']['sha256']=a.root_source_review_sha256"in candidate)
ck('exclusive output writes remain',b"with path.open('xb')as f"in candidate)
old_tree,new_tree=ast.parse(baseline),ast.parse(candidate)
old_defs={n.name:ast.get_source_segment(baseline.decode(),n)for n in old_tree.body if isinstance(n,ast.FunctionDef)}
new_defs={n.name:ast.get_source_segment(candidate.decode(),n)for n in new_tree.body if isinstance(n,ast.FunctionDef)}
ck('read/save helper bytes unchanged',old_defs==new_defs and set(new_defs)=={'read','save'})
ck('no candidate loading in generator',all(not(isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='exec'and any(isinstance(v,ast.Name)and v.id=='candidate'for v in ast.walk(n)))for n in ast.walk(ast.parse(source))))
adapter={'__name__':'_pure_adapter_concrete_issuer_negative_tests'}
exec(compile(metadata[scope['FIXED']['adapter']['path']],scope['FIXED']['adapter']['path'],'exec'),adapter)
parameters=copy.deepcopy(report['parameters'])
def mutate_root(change):
 m=dict(metadata);p=copy.deepcopy(parameters);ref=p['descriptors']['root_source_review'];doc=json.loads(m[ref['path']]);change(doc);m[ref['path']]=enc(doc);ref['sha256']=hashlib.sha256(m[ref['path']]).hexdigest()
 return adapter['build_control']('capture_issue',baseline,p,m)
refuse('rehash missing explicit issuer',lambda:mutate_root(lambda d:d.pop('issuer')))
refuse('rehash nonroot issuer',lambda:mutate_root(lambda d:d.update(issuer='peer')))
refuse('rehash incomplete source review',lambda:mutate_root(lambda d:d.update(source_review_passed=False)))
refuse('rehash execution authority',lambda:mutate_root(lambda d:d.update(execution_authorization=True)))
refuse('rehash missing source map pin',lambda:mutate_root(lambda d:d['checked_files'].pop(parameters['descriptors']['source']['path'])))
refuse('rehash missing request map pin',lambda:mutate_root(lambda d:d['checked_files'].pop(parameters['descriptors']['root_request_template']['path'])))
refuse('rehash wrong command relation',lambda:mutate_root(lambda d:d['command_template'].update(sha256='0'*64)))
def mutate_template(kind,change):
 m=dict(metadata);p=copy.deepcopy(parameters);r=p['descriptors'][kind];v=json.loads(m[r['path']]);change(v);m[r['path']]=enc(v);r['sha256']=hashlib.sha256(m[r['path']]).hexdigest()
 rr=p['descriptors']['root_source_review'];root=json.loads(m[rr['path']]);root['checked_files'][r['path']]=r['sha256']
 if kind=='command_template':root['command_template']=copy.deepcopy(r)
 m[rr['path']]=enc(root);rr['sha256']=hashlib.sha256(m[rr['path']]).hexdigest()
 return adapter['build_control']('capture_issue',baseline,p,m)
refuse('joined template cannot prefill review hash cycle',lambda:mutate_template('root_request_template',lambda d:d['runner_root_source_review'].update(sha256=report['capture_root_source_review']['sha256'])))
refuse('joined template cannot invent issued timestamp',lambda:mutate_template('root_request_template',lambda d:d.update(issued_utc='2030-01-01T00:00:00+00:00')))
refuse('joined template cannot change exact binding path',lambda:mutate_template('root_request_template',lambda d:d['binding'].update(path=scope['C']+'/other-binding.json')))
refuse('joined command cannot change interpreter',lambda:mutate_template('command_template',lambda d:d['argv'].__setitem__(0,'/bin/false')))
refuse('joined command cannot fill actual result',lambda:mutate_template('command_template',lambda d:d.update(actual_command_request={})))
refuse('changed baseline rejected',lambda:adapter['build_control']('capture_issue',baseline+b'\n',parameters,metadata))
result={'schema':'promotion_v13_concrete_capture_issuer_generation_tests_v1','source_review_passed':True,'blocking_findings':[],'checks':checks,'check_count':len(checks),'checked_source_metadata':dict(sorted(checked.items())),'candidate_only_parsed_and_compared':True,'fictional_mutations_written_to_disk':False,'candidate_or_issuer_executed':False,'actual_request_or_control_created':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
b=enc(result)
with(O/'test-results.json').open('xb')as f:f.write(b)
print(json.dumps({'test_results':str(O/'test-results.json'),'sha256':hashlib.sha256(b).hexdigest(),'checks':len(checks),'runtime_admission':False,'full_port_complete':False},sort_keys=True))
