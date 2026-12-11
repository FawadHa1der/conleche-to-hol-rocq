"""Pure G6-to-G7 source derivation; no runtime modules or payload reads."""
import ast,difflib
R='/workspace/conleche-to-hol-rocq';E=R+'/verification/cloud/evidence'
H=E+'/persistent-string-promotion-generation7-preservation-source-v1'
RH=E+'/persistent-string-promotion-generation7-preservation-root-source-v1'
BUILD='/workspace/.proof-native/linux-persistent-string-promotion-v7'
OUTER=E+'/persistent-string-promotion-actual-launch-v7';DEST=E+'/persistent-string-promotion-failure-v7'
JOBS='/workspace/.proof-native/persistent-string-promotion-generation7-preservation-jobs-v1'
ACTUAL=E+'/persistent-string-promotion-generation7-preservation-actual-v1'
REVIEW=R+'/verification/cloud/persistent-string-promotion-generation7-preservation-root-source-review-v1.json'
COLLECTION=E+'/persistent-string-promotion-gate-materialization-root-launch-v8/guard-tool-terminal-collection.json'
TEMPLATE=E+'/persistent-string-promotion-recovery-gate-source-v12/guard-command-template.json'
SOURCE=R+'/rocq/AguaLArenaNameStringPromotionPreparation.v'
SOURCE_SHA='a7debe5c5dd6c16bbbd344cb089bb72ce6bd52c17e6045a00dec6a70964f0f4e'
CHUNKS=['9c7cf9','945b4f','9a35e0','e98a5f','d92acb']

def need(v,m):
 if not v:raise ValueError(m)
def assignment_name(n):return n.targets[0].id if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)else None
def replace_assignments(source,values):
 offsets=[0]
 for line in source.encode().splitlines(keepends=True):offsets.append(offsets[-1]+len(line))
 edits=[]
 for n in ast.parse(source).body:
  k=assignment_name(n)
  if k in values:edits.append((offsets[n.lineno-1]+n.col_offset,offsets[n.end_lineno-1]+n.end_col_offset,(k+' = '+values[k]).encode()))
 need(len(edits)==len(values),'all exact assignments')
 data=source.encode()
 for begin,end,value in sorted(edits,reverse=True):data=data[:begin]+value+data[end:]
 return data.decode()
def exact_changes(source,changes):
 for before,after in changes.items():
  need(source.count(before)==1,'single literal: '+before);source=source.replace(before,after)
 return source

def derive_worker(source,pins,history_path,history,census,failed,failed_path,commands,marker_counts,failure_summary):
 need(type(pins)is dict and pins.get(SOURCE)==pins.get(BUILD+'/AguaLArenaNameStringPromotionPreparation.v')==SOURCE_SHA,'exact failed canonical/staged source pins')
 need(type(failed_path)is str and failed_path.startswith(BUILD+'/evidence/')and failed_path.endswith('/receipt.json'),'retained failed receipt path')
 need(type(history_path)is str and history_path.startswith(E+'/'),'retained compact history path')
 need(history['actual_tool_chunks']==CHUNKS,'exact five actual tool returns')
 need(type(commands)is int and commands>0 and len(history['new_leaders'])==commands,'all actual command leaders')
 need(marker_counts=={'compiled':115,'reused_partial_certificate':577},'exact692 marker boundary')
 need(type(failed['exit_code'])is int and failed['exit_code']==1 and failed['status']=='command_failed','actual compiler failure, no resource-stop inference')
 need(failed['policy']['timeout_seconds']==300 and failed['policy']['rss_cap_bytes']==4*2**30 and failed['policy']['reserve_bytes']==7*2**30,'original compile resource policy')
 need(type(failed['elapsed_seconds'])in(int,float)and failed['elapsed_seconds']>=0 and type(failed['stop_action'])is list,'exact retained failure observations')
 need(type(failure_summary)is str and failure_summary and 'AguaLArenaNameStringPromotionPreparation' in failure_summary,'retained failure summary')
 for k in('file_count','directory_count_including_root','regular_file_bytes'):need(type(census[k])is int and census[k]>0,'concrete census '+k)
 paths={'BUILD':BUILD,'OUTER':OUTER,'DEST':DEST,'FAILED':failed_path,'COLLECTION':COLLECTION,'TEMPLATE':TEMPLATE,'HISTORY':history_path,'SOURCE':SOURCE}
 values={k:'Path('+repr(v)+')'for k,v in paths.items()};values['PINS']='{Path(p):h for p,h in '+repr(dict(sorted(pins.items())))+'.items()}'
 result=replace_assignments(source,values)
 old_failure="receipt['failure']=='RuntimeError: wall time cap' and receipt['elapsed_seconds']==300.14434465199884 and receipt['policy']['timeout_seconds']==300 and receipt['policy']['rss_cap_bytes']==4*2**30 and receipt['policy']['reserve_bytes']==7*2**30 and receipt['stop_action']==[{'pid': 132797, 'signal': 15, 'start_ticks': 4915789}] and sha(FAILED.parent/'command.log')=='e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855'"
 new_failure="receipt['failure']=="+repr(failed['failure'])+" and receipt['elapsed_seconds']=="+repr(failed['elapsed_seconds'])+" and receipt['policy']['timeout_seconds']==300 and receipt['policy']['rss_cap_bytes']==4*2**30 and receipt['policy']['reserve_bytes']==7*2**30 and receipt['stop_action']=="+repr(failed['stop_action'])+" and sha(FAILED.parent/'command.log')=="+repr(failed['evidence_files']['command.log'])
 changes={
 "collection['session_id']==70628":"collection['session_id']==48634",
 repr(['fcfa63','56550b','3783ba','f9ae8f','a367fe','53318d','8aa122']):repr(CHUNKS),
 "receipt['status']=='resource_stopped' and receipt['exit_code']==-15":"receipt['status']=='command_failed' and receipt['exit_code']==1",
 "len(absence['groups'])==467":"len(absence['groups'])=="+str(len({x['pgrp']for x in history['prior_leaders']})),
 "len(history['leaders'])==582 and len(history['required_absent_pids'])==47 and history['new_controls']==[132226, 132228, 132229, 132230, 132233]":"len(history['leaders'])=="+str(len(history['leaders']))+" and len(history['required_absent_pids'])=="+str(len(history['required_absent_pids']))+" and history['new_controls']=="+repr(history['new_controls']),
 "len(result['commands'])==115 and result['commands'][-1]['label']=='compile_AguaLArenaPoolCopy0'":"len(result['commands'])=="+str(commands)+" and result['commands'][-1]['label']=='compile_AguaLArenaNameStringPromotionPreparation'",
 old_failure:new_failure,
 "'unexpected supervised wall-time failure'":"'exact retained compiler failure differs'",
 "len(markers) == 689":"len(markers) == 692",
 "sum(x['kind'] == 'compiled' for x in markers) == 112":"sum(x['kind'] == 'compiled' for x in markers) == 115",
 "==12411":"=="+str(census['file_count']),"==718":"=="+str(census['directory_count_including_root']),"==99063667":"=="+str(census['regular_file_bytes']),
 "persistent_string_promotion_failed_generation_preservation_v6":"persistent_string_promotion_failed_generation_preservation_v7",
 "'outer_session': 70628":"'outer_session': 48634","'successful_markers': 689":"'successful_markers': 692","'fresh_compiles': 112":"'fresh_compiles': 115",
 "'compile690 AguaLArenaPoolCopy0.v: supervised300s wall-time cap; command exit-15, no diagnostic source line'":repr(failure_summary)}
 result=exact_changes(result,changes)
 old,new=ast.parse(source),ast.parse(result);defs=lambda t:{n.name:n for n in t.body if isinstance(n,ast.FunctionDef)};a,b=defs(old),defs(new)
 need(set(a)==set(b)and len(a)==16,'same16 worker definitions')
 for k in a:
  if k!='main':need(ast.get_source_segment(source,a[k])==ast.get_source_segment(result,b[k]),'unchanged helper '+k)
 rest=lambda t:[ast.dump(n,include_attributes=False)for n in t.body if assignment_name(n)not in values and not(isinstance(n,ast.FunctionDef)and n.name=='main')]
 need(rest(old)==rest(new),'other module AST unchanged')
 begin,end='    need(not DEST.exists()',"    report = {'schema':"
 need(source[source.index(begin):source.index(end)]==result[result.index(begin):result.index(end)],'archive/readback/CRC/zero-padding/before-after block byte identical')
 tail="    need(inventory(controls) == before and sha(archive) == archive_sha, 'final preservation anchors changed')"
 need(tail in source and tail in result,'final inventory/archive recheck preserved')
 report={'changed_assignments':sorted(values),'main_literal_changes':changes,'unchanged_non_main_functions':sorted(k for k in a if k!='main'),'archive_readback_padding_and_reinventory_bytes_identical':True,'other_module_AST_identical':True,'source_before_is_exact_failed_module':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
 delta=''.join(difflib.unified_diff(ast.get_source_segment(source,a['main']).splitlines(True),ast.get_source_segment(result,b['main']).splitlines(True),fromfile='worker-generation6-main',tofile='worker-generation7-main'))
 return result,report,delta

def derive_root_launcher(source,history):
 need(source.count('generation6')==8,'exact generation6 route/schema occurrences')
 result=source.replace('generation6','generation7')
 changes={'persistent-string-promotion-failure-v6':'persistent-string-promotion-failure-v7',"len(history['leaders'])==582 and len(history['required_absent_pids'])==47":"len(history['leaders'])=="+str(len(history['leaders']))+" and len(history['required_absent_pids'])=="+str(len(history['required_absent_pids'])),"'complete582/47 history'":repr('complete'+str(len(history['leaders']))+'/'+str(len(history['required_absent_pids']))+' history')}
 result=exact_changes(result,changes);a,b=ast.parse(source),ast.parse(result)
 od={n.name:n for n in a.body if isinstance(n,ast.FunctionDef)};nd={n.name:n for n in b.body if isinstance(n,ast.FunctionDef)}
 need(set(od)==set(nd)and len(od)==8,'same8 launcher definitions')
 for k in od:
  if k!='main':need(ast.get_source_segment(source,od[k])==ast.get_source_segment(result,nd[k]),'unchanged launcher helper '+k)
 rest=lambda t:[ast.dump(n,include_attributes=False)for n in t.body if assignment_name(n)not in{'H','O','REVIEW'} and not(isinstance(n,ast.FunctionDef)and n.name=='main')and not(isinstance(n,ast.Expr)and isinstance(n.value,ast.Constant)and isinstance(n.value.value,str))]
 need(rest(a)==rest(b),'launcher other AST unchanged')
 return result,{'generation_route_occurrences':8,'literal_changes':changes,'unchanged_non_main_functions':sorted(k for k in od if k!='main'),'policy_unchanged':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
