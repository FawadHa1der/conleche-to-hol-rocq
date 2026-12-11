"""Pure source/metadata predicates only. Never invoke worker main or archive helpers."""
import ast,copy,datetime,hashlib,json,math,re,shlex
from pathlib import Path
ROOT=Path('/workspace/conleche-to-hol-rocq');C=ROOT/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-generation5-preservation-source-v1';OLD=E/'persistent-string-promotion-generation4-preservation-source-v2';META=E/'persistent-string-promotion-generation5-preservation-metadata-v1'
source=(H/'worker.py').read_bytes();assert hashlib.sha256(source).hexdigest()=='19e8e4ae57b7e973a2f38f4409fcae19938413f793669d0a50cb1d0a79df736a'
old=(OLD/'worker.py').read_bytes();tree=ast.parse(source);prior=ast.parse(old);defs={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)};olddefs={n.name:n for n in prior.body if isinstance(n,ast.FunctionDef)}
cases=[]
def check(name,fn,accept=True):
 try:value=fn();assert value is not False,name
 except (AssertionError,RuntimeError,ValueError,KeyError,TypeError):
  assert not accept,name+' unexpectedly refused';cases.append({'name':name,'accepted':False})
 else:assert accept,name+' unexpectedly accepted';cases.append({'name':name,'accepted':True})
for name in defs:
 if name!='main':check('byte-identical helper '+name,lambda name=name:ast.get_source_segment(source.decode(),defs[name])==ast.get_source_segment(old.decode(),olddefs[name]))
a=old.decode();b=source.decode();begin='    need(not DEST.exists()';end="    report = {'schema':"
check('archive creation complete gzip/tar readback and reinventory unchanged',lambda:a[a.index(begin):a.index(end)]==b[b.index(begin):b.index(end)])
assigns={n.targets[0].id:n for n in tree.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
pins=ast.literal_eval(assigns['PINS'].value.generators[0].iter.func.value);recipe=json.loads((H/'launch-recipe.json').read_bytes());history=json.loads((META/'history.json').read_bytes())
source_path=str(ROOT/'rocq/AguaLArenaPoolCopy0.v');source_sha='31b28fa5d3ce18ed663188c376c601727b74afc568075b0997d8c0092a0dc280';loop='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6'
check('direct failed SOURCE pin and staged equivalent',lambda:pins[source_path]==pins['/workspace/.proof-native/linux-persistent-string-promotion-v5/AguaLArenaPoolCopy0.v']==source_sha)
check('current and staged Loop9b distinct from retained before5bad',lambda:pins[str(ROOT/'rocq/AguaLArenaPoolCopy0Loop.v')]==pins['/workspace/.proof-native/linux-persistent-string-promotion-v5/AguaLArenaPoolCopy0Loop.v']==loop and pins[str(E/'pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v')]=='5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f')
def source_guard(p):assert p[source_path]==source_sha
bad=dict(pins);del bad[source_path];check('missing direct SOURCE refuses before archive',lambda:source_guard(bad),False)
bad2=dict(pins);bad2[source_path]='5'*64;check('future or wrong source digest refuses',lambda:source_guard(bad2),False)
extras={recipe[k]['path']:recipe[k]['sha256']for k in ('worker','loader')}
check('closed exact runner input union',lambda:recipe['exact_input_sha256']=={**pins,**extras}and len(pins)==2480 and len(recipe['exact_input_sha256'])==2482)
argv=recipe['runner_command_argv'];i=argv.index('--input');j=argv.index('--output');k=argv.index('--')
check('all exact inputs are passed once in sorted order',lambda:argv[i:j]==[v for p in sorted(recipe['exact_input_sha256'])for v in ('--input',p)])
check('all four expected outputs passed exactly',lambda:argv[j:k]==[v for p in recipe['expected_output_paths']for v in ('--output',p)]and len(recipe['expected_output_paths'])==4)
check('exact seven-argument worker loader',lambda:argv[k+1:]==recipe['worker_command_argv']and len(argv[k+1:])==7 and argv[-2:]==[recipe['worker']['path'],recipe['worker']['sha256']])
check('policy unchanged600s2GiB7GiB shared lock',lambda:recipe['policy']==json.loads((OLD/'launch-recipe.json').read_bytes())['policy'])
check('complete466group38control declaration',lambda:recipe['future_root_admission']['fresh_complete_leader_scan_count']==466 and recipe['future_root_admission']['all_required_control_pids']==history['required_absent_pids']and len(history['required_absent_pids'])==38)
check('inert recipe has no actual authorization',lambda:all(recipe[x]is False for x in ['ready','actual_job_started','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'])and all(recipe[x]is None for x in ['actual_fresh_absence','actual_resources','actual_root_activation','actual_terminal_collection','root_source_review','independent_source_review']))

names={'require','canon','same','strict_json','integer','utc','no_acceptance','validate_failed_collection'};scope={'json':json,'math':math,'re':re,'datetime':datetime,'shlex':shlex,'ROOT':ROOT,'OUTCOME_ORDER':ast.literal_eval(assigns['OUTCOME_ORDER'].value.func.value).split()}
exec(compile(ast.Module(body=[n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name in names],type_ignores=[]),'pure-terminal-validator','exec'),scope)
root=json.loads((C/'persistent-string-promotion-v5-failure-root-metadata-disposition-v1.json').read_bytes());outref=root['retained_copies'][str(E/'persistent-string-promotion-actual-launch-v5/outer-outcome.json')];outcome=json.loads(Path(outref['path']).read_bytes())
collection=json.loads((E/'persistent-string-promotion-gate-materialization-root-launch-v5/guard-tool-terminal-collection.json').read_bytes());template=json.loads((E/'persistent-string-promotion-gate-materialization-source-v2/guard-command-template.json').read_bytes());command=list(template['argv']);command[-1]=outcome['root_gate_sha256']
fixed_call=next(n for n in ast.walk(defs['main'])if isinstance(n,ast.Call)and any(isinstance(v,ast.Constant)and v.value=='complete fixed actual tool returns'for v in n.args))
def validate_closed(value):
 assert eval(compile(ast.Expression(fixed_call.args[0]),'pure-fixed-tool-return-vector','eval'),{'collection':value})
 return scope['validate_failed_collection'](value,command,outcome)
check('full unchanged validator plus exact production return vector accepts authenticated actual failed metadata',lambda:validate_closed(collection))
for name,mutate in [('missing poll',lambda c:c['collections'].pop(0)),('false terminal exit',lambda c:c['collections'][-1]['tool_result'].__setitem__('exit_code',0)),('normalized failed outer exit',lambda c:c['tool_result'].__setitem__('exit_code',0)),('wrong expected dispatch',lambda c:c['start']['arguments'].__setitem__('cmd','true')),('omitted stdout',lambda c:(c['collections'][-1]['tool_result'].__setitem__('output',''),c['tool_result'].__setitem__('output',''))),('fake session',lambda c:c.__setitem__('session_id',1)),('fake full completion',lambda c:c.__setitem__('full_port_complete',True))]:
 altered=copy.deepcopy(collection);mutate(altered);check('terminal refuses '+name,lambda altered=altered:validate_closed(altered),False)
main=defs['main'];calls=[n for n in ast.walk(main)if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='need']
terminal=next(n.args[0]for n in calls if 'wrong terminal generation' in [x.value for x in n.args if isinstance(x,ast.Constant)])
timeout=next(n.args[0]for n in calls if 'unexpected supervised wall-time failure' in [x.value for x in n.args if isinstance(x,ast.Constant)])
ref=root['retained_copies'][root['failure_receipt']['path']];receipt=json.loads(Path(ref['path']).read_bytes())
def predicate(expr,r,log='e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855'):
 return eval(compile(ast.Expression(expr),'pure-timeout-predicate','eval'),{'receipt':r,'result':{'status':'not_passed'},'FAILED':Path('/fictional/receipt.json'),'sha':lambda p:log})
check('signed minus15 preserved in exact terminal predicate',lambda:predicate(terminal,receipt))
check('exact actual timeout and signal evidence accepted',lambda:predicate(timeout,receipt))
for name,mutate,expr in [('outer1 cannot replace runner minus15',lambda r:r.__setitem__('exit_code',1),terminal),('command_failed cannot replace resource_stopped',lambda r:r.__setitem__('status','command_failed'),terminal),('wrong reason',lambda r:r.__setitem__('failure','other'),timeout),('wrong elapsed',lambda r:r.__setitem__('elapsed_seconds',299.0),timeout),('wrong timeout policy',lambda r:r['policy'].__setitem__('timeout_seconds',600),timeout),('wrong RSS policy',lambda r:r['policy'].__setitem__('rss_cap_bytes',2*2**30),timeout),('wrong reserve policy',lambda r:r['policy'].__setitem__('reserve_bytes',0),timeout),('wrong stop signal',lambda r:r['stop_action'][0].__setitem__('signal',9),timeout),('wrong stopped identity',lambda r:r['stop_action'][0].__setitem__('start_ticks',1),timeout)]:
 altered=copy.deepcopy(receipt);mutate(altered);check(name,lambda altered=altered,expr=expr:predicate(expr,altered),False)
check('nonempty timeout command log rejected',lambda:predicate(timeout,receipt,'1'*64),False)
result={'schema':'persistent_string_promotion_generation5_preservation_source_tests_v1','passed':len(cases),'positive':sum(x['accepted']for x in cases),'refusal':sum(not x['accepted']for x in cases),'cases':cases,'actual_metadata_pure_terminal_validated':True,'worker_main_or_archive_helpers_called':False,'runtime_payload_bytes_read_or_hashed':False,'current_process_or_resource_observation':False,'proof_acceptance':False,'full_port_complete':False}
with(H/'source-test-results.json').open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({k:v for k,v in result.items()if k!='cases'},sort_keys=True))
