"""Pure capture packet fixtures. No production source placement or actual binding."""
import ast,copy,hashlib,json
from pathlib import Path
H=Path(__file__).parent;SOURCE=H/'build.py';source=SOURCE.read_bytes()
assert hashlib.sha256(source).hexdigest()=='39fba8d1d8358ec4d28ea47c0f87941eb549a281ca401d2d36d3683b7ebcc6c9'
ns={'__name__':'_capture_packet_fixture','__file__':str(SOURCE)};exec(compile(source,str(SOURCE),'exec'),ns)
checks=[]
def yes(value,label):
 assert value,label;checks.append(label)
def no(call,label):
 try:call()
 except (ValueError,KeyError,TypeError,AssertionError):checks.append(label)
 else:raise AssertionError('accepted '+label)
def retain(metadata,path,value):
 b=ns['encode'](value);r={'path':str(path),'sha256':hashlib.sha256(b).hexdigest()};metadata[r['path']]=b;return r
static={}
for name,value in {**ns['FIXED'],**ns['BASELINES']}.items():
 b=Path(value['path']).read_bytes();assert hashlib.sha256(b).hexdigest()==value['sha256'];static[value['path']]=b
known_parameters=json.loads(static[ns['FIXED']['known_parameters']['path']])
downstream={'__name__':'_held_downstream_fixture','__file__':ns['FIXED']['downstream']['path']}
exec(compile(static[ns['FIXED']['downstream']['path']],downstream['__file__'],'exec'),downstream)
extra={key:value for key,value in known_parameters['dependencies'].items()if value is not None}
extra.update(summary_source=downstream['SUMMARY_SOURCE'],policy=downstream['POLICY'])

# Reuse the frozen fictional root-observation builder fixture in memory. Add
# real static controls to its deliberately incomplete fictional pin map, not
# the production S_C declaration. No fixture artifacts are written.
fixture_path=Path(ns['D'])/'binding-source-v1/test_build_v2.py'
fixture_source=fixture_path.read_text();cut="\nresult={'schema':'promotion_v13_binding_source_author_checks_v1'"
assert fixture_source.count(cut)==1
fixture_source=fixture_source.split(cut)[0]
anchor='pins={};rows={}'
insertion="""for extra_name,extra_ref in EXTRA_KNOWN.items():
 extra_raw=Path(extra_ref['path']).read_bytes()
 assert hashlib.sha256(extra_raw).hexdigest()==extra_ref['sha256']
 known[extra_name]=extra_ref;metadata[extra_ref['path']]=extra_raw
pins={};rows={}"""
assert fixture_source.count(anchor)==1;fixture_source=fixture_source.replace(anchor,insertion)
fixture={'__name__':'_explicit_fictional_binding_fixture','__file__':str(fixture_path),'EXTRA_KNOWN':extra}
exec(compile(fixture_source,str(fixture_path)+'#fictional-prefix','exec'),fixture)
metadata={**fixture['metadata'],**static}
for value in extra.values():
 b=Path(value['path']).read_bytes();assert hashlib.sha256(b).hexdigest()==value['sha256'];metadata[value['path']]=b
binding_raw=fixture['binding_raw'];history_raw=fixture['companion_raw']
binding_ref=ns['ref'](ns['D']+'/boundary-bindings.draft.json',binding_raw)
history_ref=ns['ref'](ns['D']+'/history-selection.json',history_raw)
metadata[binding_ref['path']]=binding_raw;metadata[history_ref['path']]=history_raw
F=H/'FICTIONAL_METADATA_NOT_WRITTEN'
binder_root={'issuer':'root','source_review_passed':True,'blocking_findings':[],'independent_source_review':ns['FIXED']['binder_peer'],'checked_files':{ns['FIXED']['binder']['path']:ns['FIXED']['binder']['sha256']},'recorded_utc':'2030-01-01T00:00:00+00:00',**ns['FALSE']}
binder_root_ref=retain(metadata,F/'binder-root.json',binder_root)
parameters={'schema':'promotion_v13_held_capture_packet_parameters_v1','source_observation':fixture['obs_ref'],'binding':binding_ref,'selected_history':history_ref,'binding_builder_root_review':binder_root_ref,**ns['FALSE']}
files,report=ns['build_packet'](parameters,metadata)
yes(len(files)==6,'six exact held output buffers')
yes(all(type(raw)is bytes for raw in files.values()),'held immutable bytes only')
for name in ['binding_or_history_generation_called','concrete_sources_placed','actual_runtime_main_called','actual_preparation_accepted',*ns['FALSE']]:
 yes(report[name]is False,'no authority '+name)
capture=files[ns['CAPTURE']+'/prepare.py'].decode();confirm=files[ns['CAPTURE']+'/acceptance/confirm-preparation.candidate.py'].decode()
ast.parse(capture);ast.parse(confirm);checks.append('both held Python sources parse')
source_ref=report['source']
command=json.loads(files[ns['CAPTURE']+'/command-template.json']);request=json.loads(files[ns['CAPTURE']+'/root-request-template.json']);terminal=json.loads(files[ns['CAPTURE']+'/terminal-collection-contract.json']);contract=json.loads(files[ns['ACCEPTANCE_CONTRACT']])
baseline={k:json.loads(static[ns['BASELINES'][k]['path']])for k in ['command','request','terminal','acceptance']}
yes(command['argv'][:5]==baseline['command']['argv'][:5],'exact interpreter and complete loader bytes conserved')
yes(command['argv'][5:8]==[source_ref['path'],source_ref['sha256'],source_ref['sha256']]and command['argv'][8]is None,'exact new source handoff and final request SHA NULL')
yes(all(command[k]is None for k in ['actual_command_request','actual_root_request','actual_tool_terminal_collection']),'all actual command controls remain NULL')
yes(request['runner_root_source_review']=={'path':report['capture_parameters']['paths']['capture']['RUNNER_REVIEW'],'sha256':None},'future runner root-review SHA remains NULL')
yes(request['issued_utc']is None,'root request issuance time remains NULL')
yes(request['source']==source_ref and request['binding']==binding_ref,'request binds exact held source and input binding')
yes(request['materializer']==known_parameters['dependencies']['materializer']and request['materializer_root_source_review']==known_parameters['dependencies']['materializer_root_review'],'request finalMAT8 roots exact')
yes(terminal['collection_fields']==baseline['terminal']['collection_fields']and len(terminal['collection_fields'])==11,'full11 collection field list unchanged')
yes(terminal['poll_fields']==baseline['terminal']['poll_fields']and terminal['start_fields']==baseline['terminal']['start_fields'],'timed poll/start fields unchanged')
yes(terminal['collection_path']==ns['ROOT_LAUNCH']+'/tool-terminal-collection.json','rootlaunchV10 terminal path')
yes(terminal['outcome_path']==report['capture_parameters']['paths']['capture']['ATTEMPT']+'/outcome.json','exact capture attempt outcome path')
yes(contract['future_record_schema']==baseline['acceptance']['future_record_schema']and contract['exact_fields']==baseline['acceptance']['exact_fields']and len(contract['exact_fields'])==24,'same24field actualacceptance schema')
yes(contract['future_record_path']==ns['ACCEPTANCE']and contract['history_path']==report['capture_parameters']['paths']['capture']['DEST']+'/post-disposition-history.json','exact future acceptance and generated history paths')
yes(contract['actual_record_issued']is False and contract['actual_preparation_accepted_by_this_contract']is False,'acceptance contract remains inert')
for name,changes in [('command',{'argv','root_request_path'}),('request',{'source','binding','materializer','materializer_root_source_review','runner_root_source_review'}),('terminal',{'collection_path','outcome_path'}),('acceptance',{'future_record_path','history_path','preparation_result_path','tool_terminal_collection_path'})]:
 new={'command':command,'request':request,'terminal':terminal,'acceptance':contract}[name];old=baseline[name]
 yes(set(new)==set(old)and all(ns['same'](new[k],old[k])for k in old.keys()-changes),'all other '+name+' fields conserved')
yes(report['capture_conservation']['remaining_AST_unchanged']is True and report['capture_conservation']['provider_calls_added']is False,'delegated reviewed capture source conservation')
yes(report['acceptance_conservation']['raw_journal_terminal_chronology_budgets_unchanged']is True,'delegated reviewed confirmer conservation')
yes('historical_representation'in capture and 'validate_initial_preparation_summary'in confirm,'V13 summary adapters composed')
yes("inventory_ref=outcome['files']['inventory']"in confirm and "history_raw=read(D/'post-disposition-history.json',history_ref['sha256'])"in confirm,'exact descriptor authenticated confirmer metadata reads')
yes(files==ns['build_packet'](parameters,metadata)[0],'deterministic held outputs')
yes(not F.exists(),'no fictional source fixture files created')
# Validated source-only preconditions fail before source placement, which the
# pure API cannot perform in either branch.
for key in ['source_observation','binding','selected_history','binding_builder_root_review']:
 bad=copy.deepcopy(parameters);bad[key]=None
 no(lambda bad=bad:ns['build_packet'](bad,metadata),'missing concrete '+key)
for flag in ns['FALSE']:
 bad=copy.deepcopy(parameters);bad[flag]=True
 no(lambda bad=bad:ns['build_packet'](bad,metadata),'false authority required '+flag)
for key in ['downstream','core2','binder','compact_fragment']:
 bad=dict(metadata);bad[ns['FIXED'][key]['path']]+=b' '
 no(lambda bad=bad:ns['build_packet'](parameters,bad),'changed exact component '+key)
for key in ['capture','command','request','terminal','acceptance','confirmer']:
 bad=dict(metadata);bad[ns['BASELINES'][key]['path']]+=b' '
 no(lambda bad=bad:ns['build_packet'](parameters,bad),'changed frozen baseline '+key)
for field,value,label in [('leaders',fixture['leaders'][:-1],'missing companion leader'),('root_history_issued',True,'issued-history claim'),('source_observation',{'path':'/FICTIONAL/changed','sha256':'0'*64},'wrong companion observation')]:
 changed=json.loads(history_raw);changed[field]=value;b=ns['encode'](changed);changed_ref=ns['ref'](history_ref['path'],b)
 changed_metadata=dict(metadata);changed_metadata[changed_ref['path']]=b;changed_parameters=copy.deepcopy(parameters);changed_parameters['selected_history']=changed_ref
 no(lambda p=changed_parameters,m=changed_metadata:ns['build_packet'](p,m),'rehashed '+label)
changed=json.loads(binding_raw);changed['input_refs'].pop(next(iter(changed['input_refs'])));b=ns['encode'](changed);br=ns['ref'](binding_ref['path'],b)
bad=dict(metadata);bad[br['path']]=b;p=copy.deepcopy(parameters);p['binding']=br
no(lambda:ns['build_packet'](p,bad),'rehashed binding omitted declared input')
for raw in [b'{"x":1,"x":2}',b'NaN',b'1e999']:
 no(lambda raw=raw:ns['strict'](raw),'strictJSON '+raw.decode())
for node in ast.walk(ast.parse(source)):
 if isinstance(node,ast.Call)and isinstance(node.func,ast.Attribute):yes(node.func.attr not in ['read_bytes','read_text','open','write','stat','lstat','now','build_records','main','create_owner','make_provider'],'no operational call '+node.func.attr)
 if isinstance(node,ast.Call)and isinstance(node.func,ast.Name):yes(node.func.id not in ['open','main'],'no operational builtin '+node.func.id)
result={'schema':'promotion_v13_capture_packet_author_source_checks_v1','source':ns['ref'](str(SOURCE),source),'check_count':len(checks),'checks':checks,'fictional_input_count':len(fixture['pins']),'fixture_metadata_path':str(F),'held_output_descriptors':report['files'],'held_output_files_written':False,'actual_root_observation_used':False,'actual_binding_or_history_generated':False,'actual_runtime_invoked':False,**ns['FALSE']}
with (H/'source-checks.json').open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'check_count':len(checks),'fictional_input_count':len(fixture['pins']),'held_output_files_written':False,'full_port_complete':False},sort_keys=True))
