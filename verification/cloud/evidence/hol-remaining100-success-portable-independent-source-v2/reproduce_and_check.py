"""Source-only reproduction and independently derived fictional terminal checks."""
import ast,contextlib,copy,hashlib,io,json
from pathlib import Path
E=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence')
S=E/'hol-remaining100-success-portable-source-v2';O=E/'hol-remaining100-success-portable-source-v1';P=E/'hol-remaining100-success-portable-independent-source-v2'
def rewrite(text,old,new):
 assert text.count(old)==1,(old,text.count(old));return text.replace(old,new)
a=(S/'test-inherited-pure.py').read_text()
a=rewrite(a,"(H/'inherited-pure-results.json').open('x')",repr(P/'reproduced-inherited-results.json').replace('PosixPath','Path')+".open('x')")
with (P/'author-inherited-output-redirect.py').open('x') as f:f.write(a)
b=(S/'test-focused-pure.py').read_text()
b=rewrite(b,"(H/'test-inherited-pure.py').read_bytes()",repr(P/'author-inherited-output-redirect.py').replace('PosixPath','Path')+'.read_bytes()')
b=rewrite(b,"(H/'inherited-pure-results.json').read_bytes()",repr(P/'reproduced-inherited-results.json').replace('PosixPath','Path')+'.read_bytes()')
b=rewrite(b,"(H/'pure-results.json').open('x')",repr(P/'reproduced-focused-results.json').replace('PosixPath','Path')+".open('x')")
with (P/'author-focused-output-redirect.py').open('x') as f:f.write(b)
auth={};out=io.StringIO()
with contextlib.redirect_stdout(out):exec(compile(b,'reviewed-author-fixtures','exec'),auth)
with (P/'reproduced-author-stdout.txt').open('x') as f:f.write(out.getvalue())
fixture=auth['fixture'];ns=fixture['ns'];rows=[]
def check(label,fn,refuse=False):
 try:fn()
 except (ValueError,RuntimeError,TypeError,KeyError,AssertionError) as err:
  if not refuse:raise
  rows.append({'name':label,'expected':'refusal','passed':True,'exception_type':type(err).__name__})
 else:
  assert not refuse,label
  rows.append({'name':label,'expected':'acceptance','passed':True})
def rawset(v,index,value):
 header,separator,tail=v['raw_stat'].rstrip('\n').rpartition(') ');xs=tail.split(' ');xs[index]=str(value);v['raw_stat']=header+separator+' '.join(xs)+'\n'
def full(mut=None,receipt_mut=None,poll=True):
 o=copy.deepcopy(fixture['outcome']);r=copy.deepcopy(fixture['receipt'])
 if mut:mut(o)
 if receipt_mut:receipt_mut(r)
 vals={'outer_outcome':o,'producer_receipt':r,'tool_collection':fixture['collection_for'](o,poll)}
 return ns['validate_terminal'](fixture['binding'],vals,fixture['raw'],fixture['recipe'],fixture['functions'])
check('full terminal immediate',lambda:full(poll=False));check('full terminal collected poll',full)
def comm(o):
 for k in ('launcher_identity','runner_identity'):o[k]['raw_stat']=o[k]['raw_stat'].replace('(fictional)','(source fixture with ) closing\nand newline)').rstrip('\n')
check('full terminal Linux comm parentheses/newline and no final LF',lambda:full(comm))
def session(o):
 for k in ('launcher_identity','runner_identity'):
  o[k]['session']=81000;rawset(o[k],3,81000)
check('independent positive session aliases',lambda:full(session))
for key in ('pid','ppid','pgrp','session','start_ticks'):
 for value in (True,1.0,'1',None):
  check('complete terminal primitive '+key+' '+repr(value),lambda key=key,value=value:full(lambda o:o['runner_identity'].update({key:value})),True)
for key,index in [('ppid',1),('pgrp',2),('session',3),('start_ticks',19)]:
 check('complete terminal mismatched raw '+key,lambda index=index:full(lambda o:rawset(o['runner_identity'],index,987654)),True)
for label,change in {
 'unknown state matched':lambda v:(v.update(state='?'),rawset(v,0,'?')),
 'nonnumeric final token':lambda v:rawset(v,49,'nonsense'),
 'bool pgrp matching one':lambda v:(v.update(pgrp=True),rawset(v,2,1)),
 'float pgrp matching numeric value':lambda v:v.update(pgrp=float(v['pgrp'])),
 'float session matching numeric value':lambda v:v.update(session=float(v['session'])),
 'extra raw alias':lambda v:v.update(starttime=v['start_ticks']),
 'missing session':lambda v:v.pop('session'),
 'zero session matched':lambda v:(v.update(session=0),rawset(v,3,0)),
 'negative parent matched':lambda v:(v.update(ppid=-1),rawset(v,1,-1)),
 'noncanonical PID header':lambda v:v.update(raw_stat='0'+v['raw_stat']),
 'NUL in comm':lambda v:v.update(raw_stat=v['raw_stat'].replace('(fictional)','(fictional\x00)')),
 'extra numeric tail':lambda v:v.update(raw_stat=v['raw_stat'].rstrip('\n')+' 0\n'),
}.items():check('full terminal refuses '+label,lambda change=change:full(lambda o:change(o['runner_identity'])),True)
for key in ('pid','pgrp','ppid','start_ticks','rss_bytes'):
 check('receipt refuses boolean '+key,lambda key=key:full(receipt_mut=lambda r:r['leader'].update({key:True})),True)
for label,change in {
 'unrecorded parent':{'ppid':90004},'float matching parent':{'ppid':90002.0},
 'unknown state':{'state':'?'},'multiple states':{'state':'SS'},
 'group mismatch':{'pgrp':90004},'negative RSS':{'rss_bytes':-1},'extra field':{'session':90003},
}.items():check('receipt '+label,lambda change=change:full(receipt_mut=lambda r:r['leader'].update(change)),True)
old=ast.parse((O/'worker.py').read_bytes());new=ast.parse((S/'worker.py').read_bytes());guard=ast.parse((E/'guard-hol-remaining100-completed-audit-v3.py').read_bytes())
def defs(t):return {n.name:n for n in t.body if isinstance(n,ast.FunctionDef)}
a,b,g=defs(old),defs(new),defs(guard);extra={'require','integer','leader','parse_fresh_proc_stat','validate_control_identity'}
assert set(b)-set(a)==extra
assert {n for n in a if ast.dump(a[n],include_attributes=False)!=ast.dump(b[n],include_attributes=False)}=={'validate_terminal'}
assert all(ast.dump(b[n],include_attributes=False)==ast.dump(g[n],include_attributes=False) for n in extra-{'validate_control_identity'})
class Original(ast.NodeTransformer):
 def visit_Constant(self,n):
  if n.value=='hol-remaining100-success-portable-source-v2':n.value='hol-remaining100-success-portable-source-v1'
  return n
comparison=copy.deepcopy(new);comparison.body=[a['validate_terminal'] if isinstance(n,ast.FunctionDef) and n.name=='validate_terminal' else n for n in comparison.body if not isinstance(n,ast.FunctionDef) or n.name not in extra]
comparison=Original().visit(comparison);assert ast.dump(comparison,include_attributes=False)==ast.dump(old,include_attributes=False)
builder=(S/'make-recipe.py').read_text().replace('hol-remaining100-success-portable-source-v2','hol-remaining100-success-portable-source-v1').replace('7168d6004360732d37a0f91d2bc3fab5d7e97e53816bb30b88aef0118d5ecab2','c786b950f953f375fbc31b45b5a8883b896b8abb25f97a77409b1ca430037528')
assert builder==(O/'make-recipe.py').read_text()
for name in ('root-bindings-template.json','exact-source-dispatch-guard.py.txt'):assert (S/name).read_bytes()==(O/name).read_bytes()
r={'schema':'hol_success_decoder_independent_identity_and_conservation_v2','worker_sha256':hashlib.sha256((S/'worker.py').read_bytes()).hexdigest(),'checks':rows,'positive':sum(x['expected']=='acceptance' for x in rows),'refusal':sum(x['expected']=='refusal' for x in rows),'conserved_v1_functions':26,'exact_guard_function_copies':4,'only_changed_existing_function':'validate_terminal','whole_module_conserved_except_reviewed_identity_delta_and_source_HERE':True,'recipe_only_source_path_and_worker_hash_changed':True,'actual_runtime_or_archive_inputs_accessed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with (P/'independent-results.json').open('x') as f:json.dump(r,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'author':json.loads((P/'reproduced-focused-results.json').read_text())['combined_total'],'independent_positive':r['positive'],'independent_refusal':r['refusal'],'conserved':26,'exact_guard_copies':4,'actual_operations':False}))
