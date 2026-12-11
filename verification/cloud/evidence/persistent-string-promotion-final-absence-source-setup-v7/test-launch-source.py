"""Pure fictional rendering only; generated executable sources are not written."""
import ast,copy,hashlib,json,re
from pathlib import Path
H=Path(__file__).resolve().parent;E=H.parent;C=E.parent
checks=[];pins={}
def check(name,value):assert value,name;checks.append(name)
def read(p):
 b=p.read_bytes();pins[str(p)]=hashlib.sha256(b).hexdigest();return b
def reject(name,fn):
 try:fn()
 except (AssertionError,ValueError,TypeError,KeyError):check(name,True)
 else:raise AssertionError(name+' accepted')
tree=ast.parse(read(H/'build-launch-source.py'));names={'digest','validate_parameters','substitutions','render'}
nodes=[n for n in tree.body if isinstance(n,ast.Assign)or isinstance(n,ast.FunctionDef)and n.name in names]
ns={'Path':Path,'ast':ast,'hashlib':hashlib,'re':re};exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pure-launch-renderer>','exec'),ns)
pending=json.loads(read(H/'parameters.pending.json'));check('three explicit unresolved pins',set(pending)==ns['PARAMETERS']and all(v is None for v in pending.values()))
reject('null real parameters inert',lambda:ns['validate_parameters'](pending))
fake={'root_source_review_sha256':'1'*64,'actual_capture_acceptance_sha256':'2'*64,'prepared_result_sha256':'3'*64}
for name in fake:
 for value in (None,True,123,'a'*63,'F'*64,'/fictional/path'):
  changed={**fake,name:value};reject('invalid '+name+' '+repr(value),lambda:ns['validate_parameters'](changed))
reject('extra parameter',lambda:ns['validate_parameters']({**fake,'unused_history_sha256':'4'*64}))
reject('missing parameter',lambda:ns['validate_parameters']({k:v for k,v in fake.items()if k!='prepared_result_sha256'}))
for name,pin in ns['BASELINES'].items():
 old=read(ns['OLD']/name);check('exact predecessor '+name,hashlib.sha256(old).hexdigest()==pin)
 output,report=ns['render'](name,old,fake);compile(output,'<fictional-source-not-executed>','exec')
 check('inverse source conservation '+name,report['inverse_substitution_byte_identical'])
 check('exact helper count '+name,len(report['unchanged_definitions'])==(2 if name=='issue-request.py'else 4))
 reject('changed predecessor '+name,lambda:ns['render'](name,old+b'\n',fake));reject('pending output refused '+name,lambda:ns['render'](name,old,pending))
 text=output.decode()
 for route in ('final-absence-source-v6','final-absence-root-launch-v7','final-absence-v7','boundary-preparation-root-actual-acceptance-v7.json'):check(name+' next route '+route,route in text)
 if name=='issue-request.py':
  check('ten exact positive sessions',"prepared['post_disposition_sessions']==[20696,35992,42707,46293,46479,64642,70628,72360,73700,87689]"in text)
  check('prepared bindingsV7 fixed','boundary-bindings-v7/preparation-result.json'in text)
  check('collector rootreviewV6 fixed','final-absence-root-source-review-v6.json'in text)
 else:
  check('synchronous null session preserved',"assert collection['session_id']is None and collection['collections']==[]"in text)
  check('root actual terminal V4 fixed','final-absence-root-actual-terminal-review-v4.json'in text)
  check('all chronology predicates retained',"assert all(ns['utc'](a)<=ns['utc'](b)for a,b in zip(times,times[1:]))"in text)
for name,pin in {'collector.py':'39ac29853c0eb91635a20469e5d3fb5fa03f35917bd2eb037ab5ae770c5a8266','command-template.json':'e5c7ba843329f498362bd815e9686ddd4cdb8816b469b84c5f5644c75d88182c','root-disposition-template.json':'f031a455a6529ae575aa48f7eda9674c46a873c7e68c198544e8df2d5573e873'}.items():check('fixed collector interface '+name,hashlib.sha256(read(E/'persistent-string-promotion-final-absence-source-v6'/name)).hexdigest()==pin)
main=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='main')
validate=min(n.lineno for n in ast.walk(main)if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='validate_parameters')
mkdir=min(n.lineno for n in ast.walk(main)if isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute)and n.func.attr=='mkdir')
check('all pins validated before exclusive output creation',validate<mkdir)
check('no renderer operational entrypoint selected',not any(isinstance(n,ast.FunctionDef)and n.name in ('main','save')for n in nodes))
check('generator does not invoke execution APIs',not any(isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id in ('exec','eval','system','run','Popen')for n in ast.walk(tree)))
report={'schema':'persistent_string_promotion_final_absence_launch_setup_v7_checks_v1','checks':checks,'total':len(checks),'checked_source_files':pins,'fictional_source_rendered_in_memory_only':True,'actual_launch_source_written':False,'actual_activation_or_scan_performed':False,'payload_or_process_reads':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(H/'source-checks.json').open('x')as f:json.dump(report,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'checks':len(checks),'full_port_complete':False}))
