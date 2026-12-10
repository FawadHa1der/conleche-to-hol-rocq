"""Exact V6 loop and comparison over fictional authenticated bytes; no runtime reads."""
import ast
import hashlib
import json
from pathlib import Path

R=Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence'
NEW=E/'persistent-string-promotion-boundary-builder-source-v3/materialize_boundary.py'
OLD=E/'persistent-string-promotion-boundary-builder-source-v2/materialize_boundary.py'
LEGACY=E/'launch-persistent-string-promotion-actual-v6.py'
RECOVERY=E/'persistent-string-promotion-recovery-gate-source-v8/recovery_operational_v8.py'
PINS={NEW:'723bfaff98e69a26868b438e960b925df6a47ed51a9cb2a2d91befb5a963ab4f',
 OLD:'c0a124febe5343c087ab963fe3804a7c720226b9bbc939aad1f52aa576892d9b',
 LEGACY:'15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42',
 RECOVERY:'bf174f0efc624744185db32f75a1abc375f6d8d6386eec45a5123e1ed75a4204'}
raws={p:p.read_bytes()for p in PINS}
assert all(hashlib.sha256(raws[p]).hexdigest()==h for p,h in PINS.items())
ALIAS='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3'
CANON=ALIAS+'.12';PRODUCTION_SHA='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'
PAYLOAD=b'{"fictional":true}\n';SHA=hashlib.sha256(PAYLOAD).hexdigest()
LEAF=str(R/'verification/cloud/evidence/FICTIONAL-ALIAS-INPUT.txt')
H={'__name__':'_independent_unchanged_V8'};exec(compile(raws[RECOVERY],str(RECOVERY),'exec'),H)
V6=ast.parse(raws[LEGACY]);pred=next(n for n in V6.body if isinstance(n,ast.FunctionDef)and n.name=='legacy_predecessors')
index=next(i for i,n in enumerate(pred.body)if isinstance(n,ast.For)and ast.unparse(n.iter)=="native['command_inputs_sha256'].items()")
nodes=pred.body[index-1:index+2]
assert isinstance(nodes[0],ast.Assign)and ast.unparse(nodes[0])=='inputs = {}'
assert isinstance(nodes[2],ast.Expr)and 'native planned command/resource identity differs'in ast.unparse(nodes[2])
require=next(n for n in V6.body if isinstance(n,ast.FunctionDef)and n.name=='require')
loop_code=compile(ast.Module(body=[require,*nodes],type_ignores=[]),'<unchanged V6 canonicalization and receipt comparison>','exec')
def fixture(old=False):
 ns={'__name__':'_independent_alias_fixture'}
 p=OLD if old else NEW;exec(compile(raws[p],str(p),'exec'),ns)
 assert ns['PYTHON']==CANON and ns['PYTHON_SHA']==PRODUCTION_SHA
 # Explicit fictional-buffer digest rebinding, never a production source change.
 ns['PYTHON_SHA']=SHA
 buffers={CANON:PAYLOAD,LEAF:b'fictional payload'}
 pins={p:hashlib.sha256(v).hexdigest()for p,v in buffers.items()}
 memory=ns['Memory'](pins,buffers);snapshot=ns['RetainedSnapshot'](memory)
 return ns,memory,snapshot,pins,buffers
CASES=[]
def check(value):
 if not value:raise AssertionError('independent alias assertion')
def yes(name,fn):fn();CASES.append({'name':name,'kind':'positive','passed':True})
def no(name,fn):
 try:fn()
 except (ValueError,KeyError,TypeError):CASES.append({'name':name,'kind':'refusal','passed':True});return
 raise AssertionError('unexpected alias acceptance '+name)
def exact_loop(old=False,wrong_receipt=False,wrong_policy=False):
 ns,m,s,p,b=fixture(old)
 native={'command_inputs_sha256':{ALIAS:SHA,LEAF:p[LEAF]},'runner_policy':{'fictional_policy':True}}
 nr={'inputs':dict(p),'policy':dict(native['runner_policy'])}
 if wrong_receipt:nr['inputs'][ALIAS]=nr['inputs'].pop(CANON)
 if wrong_policy:nr['policy']['fictional_policy']=False
 scope={'snapshot':s,'native':native,'nr':nr,'same_json':H['same']}
 exec(loop_code,scope)
 assert scope['inputs']==p and set(m.pins)==set(p) and m.buffers==b and ALIAS not in m.inputs
 assert s.files[ALIAS]==SHA and str(s.bind(ALIAS)[1])==CANON
yes('exact unchanged V6 loop plus following receipt and policy comparison',exact_loop)
no('same exact callsite refuses V2 adapter',lambda:exact_loop(old=True))
no('recorded receipt cannot be rewritten to lexical alias',lambda:exact_loop(wrong_receipt=True))
no('following unchanged V6 policy comparison still rejects',lambda:exact_loop(wrong_policy=True))
ns,m,s,p,b=fixture()
yes('bind returns lexical and canonical labels without alias read claim',lambda:check(tuple(map(str,s.bind(ALIAS)))==(ALIAS,CANON)and ALIAS not in s.files))
yes('alias full read authenticates exact canonical bytes',lambda:check(s.read(ALIAS,SHA)==PAYLOAD))
yes('observation uses lexical label without widening input maps',lambda:check(s.files[ALIAS]==SHA and m.pins==p and m.buffers==b and ALIAS not in m.inputs))
no('observed alias remains forbidden to direct Memory reader',lambda:m.read(ALIAS,SHA))
no('observed alias remains forbidden to Memory constructor',lambda:ns['Memory']({ALIAS:SHA},{ALIAS:PAYLOAD}))
no('explicit boolean expected hash is not accepted',lambda:s.file(ALIAS,True))
no('explicit wrong expected hash is not accepted',lambda:s.read(ALIAS,'a'*64))
yes('snapshot nonretained alias read returns exact digest',lambda:check(s.read(ALIAS,retain=False)==SHA))
yes('canonical buffer identity and map remain unchanged',lambda:check(s.bind(CANON)==(ns['Path'](CANON),ns['Path'](CANON))and s.read(CANON)==PAYLOAD and m.pins==p))
for alias in [ALIAS+'/',ALIAS+'.11',ALIAS.replace('/bin/','/bin//'),ALIAS+'/../python3']:
 no('unlisted lexical spelling refuses '+alias,lambda alias=alias:s.bind(alias))
ns,m,s,p,b=fixture();m.buffers[CANON]=b'changed'
no('alias authenticates current retained buffer bytes again',lambda:s.bind(ALIAS))
ns,m,s,p,b=fixture();m.pins.pop(CANON)
no('alias requires canonical pin even when bytes remain',lambda:s.read(ALIAS))
ns,m,s,p,b=fixture();s.file(ALIAS);s.files[ALIAS]='b'*64
no('conflicting lexical observation is rejected',lambda:s.file(ALIAS))
a,b=ast.parse(raws[OLD]),ast.parse(raws[NEW])
normalize=lambda t:[ast.dump(n,include_attributes=False)for n in t.body if not(isinstance(n,ast.ClassDef)and n.name=='RetainedSnapshot')]
yes('complete module outside RetainedSnapshot remains AST-identical',lambda:check(normalize(a)==normalize(b)))
defs=lambda t:{n.name:ast.dump(n,include_attributes=False)for n in t.body if isinstance(n,(ast.ClassDef,ast.FunctionDef))}
da,db=defs(a),defs(b)
yes('all29 other definitions remain identical with no additions',lambda:check(set(da)==set(db)and sum(da[n]==db[n]for n in da)==29 and da['RetainedSnapshot']!=db['RetainedSnapshot']))
print(json.dumps({'schema':'persistent_string_promotion_boundary_v3_independent_alias_checks_v1',
 'source':{'path':str(NEW),'sha256':PINS[NEW]},'checks':CASES,'check_count':len(CASES),'all_passed':True,
 'fixture_only_PYTHON_SHA_rebinding_explicit':True,'exact_V6_loop_and_following_comparison_executed':True,
 'full_historical_boundary_executed':False,'actual_binary_alias_or_runtime_metadata_read':False,
 'production_predicate_spies_used':False,'proof_acceptance':False,'full_port_complete':False},indent=2,sort_keys=True))
