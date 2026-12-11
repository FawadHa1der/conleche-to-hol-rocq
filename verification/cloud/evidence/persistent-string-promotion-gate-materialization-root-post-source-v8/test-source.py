"""Finite fictional source rendering; no operational helper is executed."""
import ast,copy,hashlib,json
from pathlib import Path
H=Path(__file__).parent;C=H.parents[1];E=C/'evidence';checked={};checks=[]
def digest(b):return hashlib.sha256(b).hexdigest()
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.is_file()and not p.is_symlink()and p.stat().st_size<=16*2**20;b=p.read_bytes();d=digest(b);assert h is None or h==d;checked[str(p)]=d;return b
def check(n,v):
 assert v,n;checks.append(n)
def reject(n,f):
 try:f()
 except(ValueError,AssertionError,TypeError,KeyError):checks.append(n)
 else:raise AssertionError(n)
def defs(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def assigns(s):return {n.targets[0].id:ast.dump(n,include_attributes=False)for n in ast.parse(s).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
source=read(H/'build-source.py').decode();ns={'__name__':'owned_pure_source_rendering','__file__':str(H/'build-source.py')}
exec(compile(ast.Module(body=[n for n in ast.parse(source).body if isinstance(n,(ast.Import,ast.ImportFrom,ast.Assign,ast.FunctionDef))],type_ignores=[]),'<source generator definitions only>','exec'),ns)
base={n:read(ns['OLD']/n,h)for n,h in ns['BASELINES'].items()};fragment=read(H/'current_base.py',ns['FRAGMENT_SHA']).decode();pending=json.loads(read(H/'parameters.pending.json'))
for stage,keys in [('post',('writer','writer_review','command','guard_command','terminal')),('issue',('root_request','command','writer_review','preparation_acceptance'))]:reject('unresolved '+stage+' rejected',lambda keys=keys:ns['parameters'](pending,keys))
p=copy.deepcopy(pending)
for i,row in enumerate(p['descriptors'].values()):row['sha256']=f'{i+1:064x}'
p['descriptors']['guard_command']['sha256']='c2f3f443a146087d39b34ee2dcc17a02c48c9fc30921effd36815870c885ed42';p['descriptors']['preparation_acceptance']['sha256']='a2634904ebae164578a9bda4dcc2e1233d8fae5b1c33dc98ade8ba56fdcc5db1'
post,pr=ns['render_post'](p,base,fragment);issued,ir=ns['render_issue'](p,base)
a=base['review-writer.py'].decode();b=post['review-writer.py'].decode();olddefs,newdefs=defs(a),defs(b)
check('all26 post definitions byte-identical',olddefs==newdefs and len(newdefs)==26)
check('current_base exact same V7 projection',newdefs['current_base']==fragment.rstrip())
x,y=assigns(a),assigns(b);changed={k for k in x if x[k]!=y[k]}
check('exact nine post module binding changes',changed=={'H','SELF','OUT','ACCEPTANCE','COLLECTION','WRITER','WRITER_REVIEW','COMMAND','TERMINAL'})
check('conservation report agrees with actual AST changes',sorted(changed)==pr['changed_module_assignments']and pr['changed_definitions']==[]and len(pr['unchanged_definitions'])==26)
check('same guard command source tuple',x['GUARD_COMMAND']==y['GUARD_COMMAND'])
check('all3 issuer definitions byte-identical',defs(base['issue-request.py'].decode())==defs(issued['issue-request.py'].decode())and len(defs(issued['issue-request.py'].decode()))==3)
check('issuer exact eleven rules twelve occurrences',len(ir['literal_substitutions'])==11 and sum(r['count']for r in ir['literal_substitutions'])==12)
issue=issued['issue-request.py'].decode();oldissue=base['issue-request.py'].decode()
for needle in ['expected_count<=16382 and expected_bytes<=2*2**30','persistent-string-promotion-boundary-bindings-v7/root-one-shot-gate.json','persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json','a2634904ebae164578a9bda4dcc2e1233d8fae5b1c33dc98ade8ba56fdcc5db1']:
 check('unchanged issuer '+needle,issue.count(needle)==oldissue.count(needle)and issue.count(needle)>0)
for needle in ['persistent-string-promotion-final-boundary-review-root-capsule-v8.json','persistent-string-promotion-final-boundary-review-v8/independent-final-boundary-review.json','persistent-string-promotion-final-boundary-review-root-actual-acceptance-v8.json']:
 check('exact retry boundary binding '+needle,needle in issue)
t=json.loads(post['post-command-template.json']);ot=json.loads(base['post-command-template.json'])
check('same10argv post loader/two late hashes',len(t['argv'])==10 and t['argv'][:5]==ot['argv'][:5]and t['argv'][-2:]==[None,None])
check('post template binds rendered source bytes',t['argv'][5]==str(ns['OUT']/'review-writer.py')and t['argv'][6]==t['argv'][7]==digest(post['review-writer.py']))
check('post builder helper definition unchanged',defs(base['build-post-request.py'].decode())==defs(post['build-post-request.py'].decode()))
for key in ('guard_command','preparation_acceptance'):
 bad=copy.deepcopy(p);bad['descriptors'][key]['sha256']='f'*64;reject('changed fixed '+key+' rejected',lambda bad=bad,key=key:ns['parameters'](bad,(key,)))
for key in ns['PATHS']:
 bad=copy.deepcopy(p);bad['descriptors'][key]['sha256']=None;reject('missing '+key+' rejected',lambda bad=bad,key=key:ns['parameters'](bad,(key,)))
for path,sha in [(C/'persistent-string-promotion-final-boundary-v7-root-refusal-disposition-v1.json','f7d1b81f79f473fa73b14262b873c6b5c0a1954af84c570ef2889681c1ca06b0'),(C/'persistent-string-promotion-boundary-v7-refusal-independent-review-v1.json','c12200520ad8ef398e2ca381baf32b02a75034661f87c11e162e6acc64f8f39d'),(C/'persistent-string-promotion-gate-materialization-root-post-root-source-review-v7.json','8f859a025a673de539af8d6d8be4d6fca35091876574841f3ea6db56c0e8b044')]:read(path,sha)
check('actual runtime output directory remains absent',not ns['OUT'].exists())
report={'schema':'promotion_v8_post_generator_source_checks_v1','checks':checks,'check_count':len(checks),'checked_files':checked,'fictional_hashes_used_only_in_memory':True,'actual_runtime_helpers_generated':False,'operational_helpers_executed':False,'proof_acceptance':False,'full_port_complete':False}
with(H/'source-checks.json').open('x')as f:json.dump(report,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'checks':len(checks),'report_sha256':digest((H/'source-checks.json').read_bytes()),'full_port_complete':False},sort_keys=True))
