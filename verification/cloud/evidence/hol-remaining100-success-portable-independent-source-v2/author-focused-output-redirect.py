"""Source-only identity counterexamples and strict parser checks on fictional records."""
import ast,contextlib,copy,hashlib,io,json
from pathlib import Path
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-portable-source-v2')
fixture={};output=io.StringIO()
with contextlib.redirect_stdout(output):exec(compile(Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-portable-independent-source-v2/author-inherited-output-redirect.py').read_bytes(),'inherited-source-fixtures','exec'),fixture)
ns=fixture['ns'];base=copy.deepcopy(fixture['outcome']['runner_identity'])
counts={'positive':0,'refusal':0,'structural':0};cases=[]
def check(label,fn,refuse=False,structural=False):
 try:result=fn()
 except (ValueError,RuntimeError,TypeError,KeyError,AssertionError):assert refuse,label;counts['refusal']+=1
 else:
  assert not refuse,label
  if structural:assert result,label
  counts['structural' if structural else 'positive']+=1
 cases.append(label)
def valid(value):return ns['validate_control_identity'](value,90002,90001)
def change_raw(value,index,token):
 header,separator,tail=value['raw_stat'].rstrip('\n').rpartition(') ');parts=tail.split(' ');parts[index]=token
 value['raw_stat']=header+separator+' '.join(parts)+'\n'
check('complete fictional strict control identity',lambda:valid(base))
for state in 'RSDZTtXxKWPI':
 v=copy.deepcopy(base);v['state']=state;change_raw(v,0,state)
 check('permitted Linux state '+state,lambda v=v:valid(v))
for key in ('pid','ppid','pgrp','session','start_ticks'):
 for value in (True,1.0,'1',0,-1):
  v=copy.deepcopy(base);v[key]=value
  check('strict primitive '+key+' '+repr(value),lambda v=v:valid(v),True)
for index in range(1,50):
 v=copy.deepcopy(base);change_raw(v,index,'not-a-number')
 check('full numeric stat token '+str(index),lambda v=v:valid(v),True)
for label,fn in {
 'extra alias':lambda v:v.update(extra=True),'missing session':lambda v:v.pop('session'),
 'invalid state matched':lambda v:(v.update(state='?'),change_raw(v,0,'?')),
 'mismatched state':lambda v:v.update(state='R'),
 'matched bool pgrp':lambda v:(v.update(pgrp=True),change_raw(v,2,'1')),
 'mismatched session':lambda v:v.update(session=v['session']+1),
 'matched negative session':lambda v:(v.update(session=-1),change_raw(v,3,'-1')),
 'zero start alias':lambda v:(v.update(start_ticks=0),change_raw(v,19,'0')),
 'missing header delimiter':lambda v:v.update(raw_stat=v['raw_stat'].replace(' (',' ',1)),
 'noncanonical PID header':lambda v:v.update(raw_stat='0'+v['raw_stat']),
 'signed PID header':lambda v:v.update(raw_stat='+'+v['raw_stat']),
 'NUL in command':lambda v:v.update(raw_stat=v['raw_stat'].replace('(fictional)','(fictional\x00)')),
 'short stat tail':lambda v:v.update(raw_stat=v['raw_stat'].rsplit(' ',1)[0]+'\n'),
 'extra numeric stat field':lambda v:v.update(raw_stat=v['raw_stat'].rstrip('\n')+' 0\n'),
 'double newline tail':lambda v:v.update(raw_stat=v['raw_stat']+'\n'),
 'tab numeric separator':lambda v:v.update(raw_stat=v['raw_stat'].replace(' 12345 ','\t12345 ',1)),
}.items():
 v=copy.deepcopy(base);fn(v);check(label,lambda v=v:valid(v),True)
v=copy.deepcopy(base);v['raw_stat']=v['raw_stat'].replace('(fictional)','(fictional ) name with spaces)')
check('Linux comm with spaces and closing parentheses',lambda:valid(v))
# Recreate all three V1 probes through the full terminal validator and complete regenerated collection.
probes=[]
for label,fn in [
 ('matched invalid state',lambda v:(v['runner_identity'].update(state='?'),change_raw(v['runner_identity'],0,'?'))),
 ('nonnumeric final raw token',lambda v:change_raw(v['runner_identity'],49,'notnumeric')),
 ('matched boolean process group',lambda v:(v['runner_identity'].update(pgrp=True),change_raw(v['runner_identity'],2,'1'))),
]:
 v=copy.deepcopy(fixture['outcome']);fn(v)
 values={'outer_outcome':v,'producer_receipt':fixture['receipt'],'tool_collection':fixture['collection_for'](v)}
 check('full terminal refuses V1 counterexample '+label,lambda values=values:ns['validate_terminal'](fixture['binding'],values,fixture['raw'],fixture['recipe'],fixture['functions']),True)
 probes.append({'name':label,'fictional_only':True,'v2_rejected':True})
for label,change in {'unknown receipt state':{'state':'?'},'bool receipt group':{'pgrp':True},
 'bool receipt start':{'start_ticks':True},'negative receipt RSS':{'rss_bytes':-1},'extra receipt key':{'unknown':True}}.items():
 receipt=copy.deepcopy(fixture['receipt']);receipt['leader'].update(change)
 values={'outer_outcome':fixture['outcome'],'producer_receipt':receipt,'tool_collection':fixture['collection_for'](fixture['outcome'])}
 check(label,lambda values=values:ns['validate_terminal'](fixture['binding'],values,fixture['raw'],fixture['recipe'],fixture['functions']),True)
deps=json.loads((H/'source-dependencies.json').read_bytes())
tree=ast.parse((H/'worker.py').read_bytes());defs=lambda t:{n.name:n for n in t.body if isinstance(n,ast.FunctionDef)}
new=defs(tree);old=defs(ast.parse((H.parent/'hol-remaining100-success-portable-source-v1/worker.py').read_bytes()))
guard=defs(ast.parse((H.parent/'guard-hol-remaining100-completed-audit-v3.py').read_bytes()))
for name in deps['unchanged_v1_worker_functions']:
 check('unchanged V1 definition '+name,lambda name=name:ast.dump(new[name],include_attributes=False)==ast.dump(old[name],include_attributes=False),structural=True)
for name in deps['exact_guard_function_copies']:
 check('exact strict guard definition '+name,lambda name=name:ast.dump(new[name],include_attributes=False)==ast.dump(guard[name],include_attributes=False),structural=True)
for p,h in deps['source_only_dependencies'].items():
 check('fixed source dependency '+Path(p).name,lambda p=p,h=h:hashlib.sha256(Path(p).read_bytes()).hexdigest()==h,structural=True)
inherited=json.loads(Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-portable-independent-source-v2/reproduced-inherited-results.json').read_bytes());assert inherited['total']==118
result={'schema':'hol_remaining100_success_portable_strict_identity_pure_v2','counts':counts,'total':sum(counts.values()),
 'cases':cases,'inherited_cases':118,'combined_total':118+sum(counts.values()),'inherited_complete_stdout':output.getvalue(),
 'v1_counterexamples':probes,'actual_runtime_inputs_or_operational_calls':False,'proof_acceptance':False,'full_port_complete':False}
with Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-portable-independent-source-v2/reproduced-focused-results.json').open('x') as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'counts':counts,'focused_total':result['total'],'inherited_cases':118,'combined_total':result['combined_total'],'actual_operational_calls':False},sort_keys=True))
