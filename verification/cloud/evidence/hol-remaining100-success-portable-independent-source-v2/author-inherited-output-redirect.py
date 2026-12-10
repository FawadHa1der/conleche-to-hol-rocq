"""Pure fictional/mocked checks; never calls main or reads actual archive/runtime paths."""
import ast,base64,contextlib,copy,datetime,decimal,hashlib,io,json,math,os,re,shlex,stat,tarfile,types
from pathlib import Path,PurePosixPath
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-portable-source-v2')
worker=(H/'worker.py').read_bytes();tree=ast.parse(worker)
ns={k:v for k,v in globals().items() if k not in ('ns','tree')}
nodes=[n for n in tree.body if isinstance(n,ast.Assign) or isinstance(n,ast.FunctionDef) and n.name!='main']
exec(compile(ast.Module(body=nodes,type_ignores=[]),'source-selected-pure-functions','exec'),ns)
dependencies=json.loads((H/'source-dependencies.json').read_bytes())['source_only_dependencies']
def read_source(path):
 raw=Path(path).read_bytes();assert hashlib.sha256(raw).hexdigest()==dependencies[str(path)];return raw
counts={'positive':0,'refusal':0,'structural':0};cases=[]
def check(label,fn,refuse=False,structural=False):
 try:value=fn()
 except (RuntimeError,ValueError,TypeError,KeyError,AssertionError):assert refuse,label;counts['refusal']+=1
 else:
  assert not refuse,label
  if structural:assert value,label
  counts['structural' if structural else 'positive']+=1
 cases.append(label)
for size,expected in [(1,[1]),(48*2**20,[48*2**20]),(48*2**20+1,[48*2**20,1]),(96*2**20,[48*2**20]*2),(100*2**20,[48*2**20]*2+[4*2**20])]:
 check('dynamic positive part sizing '+str(size),lambda size=size,expected=expected:ns['part_sizes'](size)==expected,structural=True)
for value in (0,-1,True,1.0,'1',2*2**30+1):check('invalid whole length '+repr(value),lambda value=value:ns['part_sizes'](value),True)
check('bounded maximum part sizes',lambda:len(ns['part_sizes'](2*2**30))==43 and all(n<=50*2**20 for n in ns['part_sizes'](2*2**30)),structural=True)
outer_template=json.loads(read_source(ns['OUTER_TEMPLATE']))
binding={'schema':'hol_remaining100_success_portable_root_bindings_v1','issuer':'root','recorded_utc':'2030-01-01T00:00:03+00:00',
 'archive':{'path':str(ns['ARCHIVE']),'sha256':'a'*64,'bytes':101},'producer_receipt':{'path':str(ns['JOBS']/'20300101T000000-0123456789abcdef0123456789abcdef/receipt.json'),'sha256':'b'*64},
 'outer_argv':copy.deepcopy(outer_template['argv']),**{k:False for k in ('compiler_launch_authorized','proof_acceptance','full_port_complete')}}
for k,p in ns['FIXED_REFS'].items():binding[k]={'path':str(p),'sha256':'c'*64}
binding['outer_argv'][-1]=binding['root_activation']['sha256']
check('closed fictional root binding',lambda:ns['validate_binding'](binding,outer_template))
def mutate_binding(fn):
 value=copy.deepcopy(binding);fn(value);ns['validate_binding'](value,outer_template)
for label,fn in {
 'extra field':lambda v:v.update(extra=True),'nonroot':lambda v:v.update(issuer='other'),
 'unknown schema':lambda v:v.update(schema='other'),'missing metadata':lambda v:v.pop('root_observation'),
 'archive path traversal':lambda v:v['archive'].update(path='/workspace/../archive'),
 'zero archive':lambda v:v['archive'].update(bytes=0),'boolean archive':lambda v:v['archive'].update(bytes=True),
 'unbounded archive':lambda v:v['archive'].update(bytes=2*2**30+1),'invalid hash':lambda v:v['archive'].update(sha256='bad'),
 'wrong receipt root':lambda v:v['producer_receipt'].update(path='/workspace/other/20300101T000000-0123456789abcdef0123456789abcdef/receipt.json'),
 'wrong attempt format':lambda v:v['producer_receipt'].update(path=str(ns['JOBS']/'unlisted/receipt.json')),
 'extra receipt descriptor':lambda v:v['producer_receipt'].update(extra=True),
 'wrong argv hash':lambda v:v['outer_argv'].__setitem__(-1,'d'*64),
 'mutated executable':lambda v:v['outer_argv'].__setitem__(0,'/usr/bin/python3'),
 **{k:(lambda v,k=k:v.update({k:True})) for k in ('compiler_launch_authorized','proof_acceptance','full_port_complete')}
}.items():check('binding refuses '+label,lambda fn=fn:mutate_binding(fn),True)
base=json.loads(read_source(ns['BASE_INVENTORY']));plan=json.loads(read_source(ns['PLAN']));inventory=copy.deepcopy(base)
extra={**plan['extra_controls'],str(ns['PLAN']):ns['SOURCE_PINS'][str(ns['PLAN'])]}
for path,digest in extra.items():
 if path not in {v['path'] for v in base.values()}:
  inventory['source-controls/'+path.lstrip('/')]=dict(path=path,kind='file',sha256=digest,
     **{k:(stat.S_IFREG|0o600 if k=='mode' else 1) for k in ns['STAT_KEYS']})
manifest={k:None for k in ns['MANIFEST_KEYS']}
manifest.update(schema='hol_remaining100_successful_generation_preservation_v1',recorded_utc='2030-01-01T00:00:01+00:00',
 archive=binding['archive'],inventory_before_sha256=binding['inventory_before']['sha256'],inventory_after_sha256=binding['inventory_after']['sha256'],
 original_inventory_sha256=ns['SOURCE_PINS'][str(ns['BASE_INVENTORY'])],source_control_plan_sha256=ns['SOURCE_PINS'][str(ns['PLAN'])],
 original_members=1639,members=1645,original_file_count=1518,original_file_bytes=641464318,retained_completed_auditor_session=98727,
 retained_completed_auditor_exit_code=0,accepted_HOL_replay_units_unchanged=342,tar_end_zero_padding_bytes=9728,
 external_legacy_payloads=ns['EXTERNAL'],scope=ns['MANIFEST_SCOPE'])
for k in ('all_declared_members_preserved','single_gzip_envelope_crc_size_eof_checked','complete_tar_membership_bytes_metadata_checked','original42729_terminal_still_lost','originals_unchanged','whole_selected_generation_preserved'):manifest[k]=True
for k in ('original_tool_terminal_collected','original_parent_exit_reobserved','external_legacy_payloads_embedded','standalone_full_prior_evidence_closure','kernel_executed','compiler_launch_authorized','usable_as_origin','proof_acceptance','full_port_complete'):manifest[k]=False
check('fictional complete inventory and actual-padding field',lambda:ns['validate_expected'](inventory,manifest,binding,base,plan))
for key in ('original_members','members','original_file_count','original_file_bytes','retained_completed_auditor_session','retained_completed_auditor_exit_code','accepted_HOL_replay_units_unchanged'):
 value=copy.deepcopy(manifest);value[key]=True
 check('strict typed manifest '+key,lambda value=value:ns['validate_expected'](inventory,value,binding,base,plan),True)
for key in ('original_tool_terminal_collected','original_parent_exit_reobserved','external_legacy_payloads_embedded','standalone_full_prior_evidence_closure','kernel_executed','compiler_launch_authorized','usable_as_origin','proof_acceptance','full_port_complete'):
 value=copy.deepcopy(manifest);value[key]=True
 check('manifest authority/gap refusal '+key,lambda value=value:ns['validate_expected'](inventory,value,binding,base,plan),True)
for label,fn in {'extra manifest':lambda v:v.update(extra=True),'wrong archive':lambda v:v['archive'].update(sha256='d'*64),
 'wrong inventory hash':lambda v:v.update(inventory_before_sha256='d'*64),'wrong legacy map':lambda v:v['external_legacy_payloads'].pop(next(iter(v['external_legacy_payloads']))),
 'too short padding':lambda v:v.update(tar_end_zero_padding_bytes=512),'too long padding':lambda v:v.update(tar_end_zero_padding_bytes=20000),
 'wrong source scope':lambda v:v.update(scope='new proof acceptance')}.items():
 value=copy.deepcopy(manifest);fn(value);check(label,lambda value=value:ns['validate_expected'](inventory,value,binding,base,plan),True)
original_name=next(iter(base));extra_name=next(n for n in inventory if n not in base)
for label,fn in {'missing member':lambda v:v.pop(extra_name),'changed original row':lambda v:v[original_name].update(mtime_ns=1),
 'changed source control':lambda v:v[extra_name].update(sha256='d'*64),'wrong added path':lambda v:v[extra_name].update(path='/workspace/other'),
 'hardlink':lambda v:v[extra_name].update(nlink=2),'boolean size':lambda v:v[extra_name].update(size=True),
 'special member':lambda v:v[extra_name].update(mode=stat.S_IFIFO),'extra stat key':lambda v:v[extra_name].update(extra=True)}.items():
 value=copy.deepcopy(inventory);fn(value);check(label,lambda value=value:ns['validate_expected'](value,manifest,binding,base,plan),True)
post_raw=read_source(ns['POST']);functions=ns['collection_functions'](post_raw)
def ident(pid,ppid,group):
 fields=['S']+['0']*49;fields[1]=str(ppid);fields[2]=str(group);fields[3]=str(group);fields[19]='12345'
 return {'pid':pid,'ppid':ppid,'pgrp':group,'start_ticks':12345,'state':'S','session':group,'raw_stat':str(pid)+' (fictional) '+' '.join(fields)+'\n'}
recipe=json.loads(read_source(ns['RECIPE']))
raw=json.dumps({'attempt':str(Path(binding['producer_receipt']['path']).parent),'status':'command_passed_not_proof_accepted','failure':None}).encode()+b'\n'
binding['outer_transcript']['sha256']=hashlib.sha256(raw).hexdigest()
outcome={'schema':'hol_remaining100_success_preservation_outer_outcome_v1','outer_exit_code':0,'runner_exit_code':0,'error':None,
 'receipt_refs':[binding['producer_receipt']],'all_command_receipts_listed':True,'unrecorded_child_group_identity':False,
 'recipe':{'path':str(ns['RECIPE']),'sha256':ns['SOURCE_PINS'][str(ns['RECIPE'])]},'root_disposition':binding['root_activation'],
 'source':{'path':binding['outer_argv'][5],'sha256':binding['outer_argv'][6]},'direct_tool_terminal_collected':False,'root_terminal_verification':None,
 'later_history_role':'ordinary_proof_or_audit','compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False,
 'started_utc':'2030-01-01T00:00:00+00:00','finished_utc':'2030-01-01T00:00:01+00:00',
 'launcher_pid':90001,'runner_pid':90002,'control_pids':[90001,90002],'launcher_identity':ident(90001,80001,80000),'runner_identity':ident(90002,90001,80000),
 'runner_combined_output':{'path':binding['outer_transcript']['path'],'exists':True,'byte_count':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'encoding':'base64','data':base64.b64encode(raw).decode()}}
receipt={'schema':1,'runner_sha256':ns['RUNNER_SHA'],'exit_code':0,'status':'command_passed_not_proof_accepted','failure':None,
 'scope':'command execution evidence only','proof_acceptance':False,'full_port_complete':False,'inputs':recipe['exact_input_sha256'],'command':recipe['worker_command_argv'],
 'outputs':{str(ns['ARCHIVE']):binding['archive']['sha256'],**{binding[k]['path']:binding[k]['sha256'] for k in ('producer_manifest','inventory_before','inventory_after')}},
 'started_utc':'2030-01-01T00:00:00+00:00','finished_utc':'2030-01-01T00:00:01+00:00',
 'leader':{'pid':90003,'pgrp':90003,'ppid':90002,'start_ticks':12346,'rss_bytes':100,'state':'S'}}
def collection_for(value,poll=False):
 output=functions['canon'](value)+'\n'
 arguments={'cmd':shlex.join(binding['outer_argv']),'workdir':str(ns['ROOT']),'max_output_tokens':10000,'yield_time_ms':1000}
 start={'tool':'exec_command','arguments':arguments,'tool_result':{'chunk_id':'fixture-start','wall_time_seconds':0.1,'original_token_count':10,'output':output}}
 polls=[];session=None
 if poll:
  session=999;start['tool_result'].update(session_id=session,output=output[:20]);last={'tool':'write_stdin','arguments':{'session_id':session,'chars':'','yield_time_ms':1000,'max_output_tokens':10000},'tool_result':{'chunk_id':'fixture-final','wall_time_seconds':0.1,'original_token_count':10,'output':output[20:],'exit_code':0},'recorded_utc':'2030-01-01T00:00:02+00:00'};polls=[last]
 else:start['tool_result']['exit_code']=0;last=start
 return {'schema':'hol_remaining100_success_preservation_actual_tool_terminal_collection_v1','recorded_utc':'2030-01-01T00:00:02+00:00','session_id':session,
 **{k:copy.deepcopy(last[k]) for k in ('tool','arguments','tool_result')},'start':start,'collections':polls,'direct_tool_terminal_collected':True,'proof_acceptance':False,'full_port_complete':False}
for poll in (False,True):
 values={'outer_outcome':outcome,'producer_receipt':receipt,'tool_collection':collection_for(outcome,poll)}
 check('complete fictional terminal '+str(poll),lambda values=values:ns['validate_terminal'](binding,values,raw,recipe,functions))
for label,fn in {'transport nonzero':lambda v:v['tool_result'].update(exit_code=1),
 'missing actual terminal':lambda v:v.update(direct_tool_terminal_collected=False),
 'stdout missing':lambda v:v['start']['tool_result'].update(output=''),
 'extra collection key':lambda v:v.update(extra=True),'bad schema':lambda v:v.update(schema='other'),
 'wrong command':lambda v:v['start']['arguments'].update(cmd='different'),
 'session bool':lambda v:v.update(session_id=True),'poll bool':lambda v:v['collections'][0]['arguments'].update(session_id=True)}.items():
 v=collection_for(outcome,True);fn(v);check('collection '+label,lambda v=v:ns['validate_collection'](v,binding['outer_argv'],outcome,functions),True)
for label,fn in {'wrong runner parent':lambda v:v['runner_identity'].update(ppid=70001),
 'wrong raw stat':lambda v:v['launcher_identity'].update(raw_stat='malformed'),
 'boolean control':lambda v:v.update(launcher_pid=True),
 'truncated controls':lambda v:v.update(control_pids=[90001]),
 'unlisted child':lambda v:v.update(unrecorded_child_group_identity=True),
 'wrong source':lambda v:v['source'].update(sha256='d'*64),
 'false prior collection':lambda v:v.update(direct_tool_terminal_collected=True),
 'compiler authority':lambda v:v.update(compiler_launch_authorized=True),
 'changed transcript':lambda v:v['runner_combined_output'].update(data='eA==')}.items():
 v=copy.deepcopy(outcome);fn(v);values={'outer_outcome':v,'producer_receipt':receipt,'tool_collection':collection_for(v)}
 check('terminal '+label,lambda values=values:ns['validate_terminal'](binding,values,raw,recipe,functions),True)
for label,fn in {'missing output':lambda v:v['outputs'].pop(str(ns['ARCHIVE'])),
 'wrong input':lambda v:v['inputs'].pop(next(iter(v['inputs']))),
 'wrong receipt parent':lambda v:v['leader'].update(ppid=1),
 'boolean resource':lambda v:v['leader'].update(rss_bytes=True),
 'exit nonzero':lambda v:v.update(exit_code=1),'changed command':lambda v:v.update(command=[])}.items():
 v=copy.deepcopy(receipt);fn(v);values={'outer_outcome':outcome,'producer_receipt':v,'tool_collection':collection_for(outcome)}
 check('receipt '+label,lambda values=values:ns['validate_terminal'](binding,values,raw,recipe,functions),True)
builder_ns={'__name__':'pure_recipe_fixture'};exec(compile((H/'make-recipe.py').read_bytes(),'pure-recipe-builder','exec'),builder_ns)
concrete=builder_ns['make_recipe'](worker,binding,'e'*64)
check('pure concrete recipe one dynamic part plus reports',lambda:concrete['expected_part_sizes']==[101] and len(concrete['expected_output_paths'])==3,structural=True)
check('recipe worker exact binding SHA',lambda:concrete['worker_command_argv'][-1]=='e'*64 and concrete['worker_command_argv'][1:4]==['-I','-B','-c'],structural=True)
check('recipe ordinary role no authority',lambda:concrete['later_history_role']=='ordinary_proof_or_audit' and all(concrete[k] is False for k in ('ready','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete')),structural=True)
check('recipe actual anchors null',lambda:all(concrete[k]is None for k in ('actual_job','actual_terminal_collection','actual_root_activation','actual_fresh_absence','actual_resources','actual_portable_parts')),structural=True)
check('changed worker buffer refused',lambda:builder_ns['make_recipe'](worker+b'\n',binding,'e'*64),True)
for name in json.loads((H/'source-dependencies.json').read_bytes())['unchanged_helper_functions']:
 old=ast.parse(read_source(H.parent/'hol-completed-audit-portable-source-v1/worker.py'))
 a=next(n for n in old.body if isinstance(n,ast.FunctionDef) and n.name==name);b=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name==name)
 check('unchanged independently reviewed helper '+name,lambda a=a,b=b:ast.dump(a,include_attributes=False)==ast.dump(b,include_attributes=False),structural=True)
# Only in-memory copy and recombination callbacks; no tar/gzip parser or filesystem row is invoked.
payload=b'fictional portable bytes\x00\xff';destination=io.BytesIO();digest=hashlib.sha256()
check('pure bounded byte copy',lambda:ns['copy_exact'](io.BytesIO(payload),destination,len(payload),digest))
check('pure copy exact digest',lambda:destination.getvalue()==payload and digest.hexdigest()==hashlib.sha256(payload).hexdigest(),structural=True)
check('short fictional copy refuses',lambda:ns['copy_exact'](io.BytesIO(b'x'),io.BytesIO(),2,hashlib.sha256()),True)
part={'index':0,'name':ns['ARCHIVE'].name+'.part-000','bytes':len(payload),'sha256':hashlib.sha256(payload).hexdigest()}
ns['row']=lambda p:{'kind':'file','size':len(payload),'sha256':part['sha256']}
@contextlib.contextmanager
def fictional_open(path,item):yield io.BytesIO(payload)
ns['opened']=fictional_open
check('complete fictional concatenation',lambda:ns['recombine']([part],len(payload),part['sha256']))
for label,change in {'wrong index':{'index':True},'wrong name':{'name':'other'},'wrong size':{'bytes':1},'wrong hash':{'sha256':'d'*64},'extra key':{'extra':True}}.items():
 value={**part,**change};check('parts '+label,lambda value=value:ns['recombine']([value],len(payload),part['sha256']),True)
check('omitted part',lambda:ns['recombine']([],len(payload),part['sha256']),True)
check('wrong concatenation hash',lambda:ns['recombine']([part],len(payload),'d'*64),True)
result={'schema':'hol_remaining100_success_portable_source_pure_checks_v1','counts':counts,'total':sum(counts.values()),'cases':cases,
 'only_source_retained_inventory_metadata_and_fictional_callbacks':True,'actual_original_artifact_reads':False,
 'actual_main_archive_decode_split_scan_resource_lock_runner_calls':False,'proof_acceptance':False,'full_port_complete':False}
with Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-portable-independent-source-v2/reproduced-inherited-results.json').open('x') as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'counts':counts,'total':result['total'],'actual_operational_calls':False},sort_keys=True))
