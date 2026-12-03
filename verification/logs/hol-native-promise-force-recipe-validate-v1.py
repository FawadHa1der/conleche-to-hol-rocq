"""Read-only validation of fixed force controls and one later proof request."""
from pathlib import Path
import ast,difflib,hashlib,importlib.util,json,re,stat,subprocess,sys,tempfile
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 p=Path(p).resolve(strict=True);assert stat.S_ISREG(p.lstat().st_mode)
 return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p):return json.loads(Path(p).read_text())
def ref(e):assert sha(e['path'])==e['sha256'];return Path(e['path'])
CL=dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=3145728)
PL=dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=4194304)
CRC=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M)
def inputs(recipe):
 for f,h in recipe['files'].items():assert sha(f)==h,('recipe pin',f)
 plan=load(ref(recipe['plan']));c=load(ref(plan['controls_proposal']));p=load(ref(plan['proof_template']))
 return plan,c,p
def pins(q,b):
 result=dict(b['pinned_files'])
 for f,h in q['additional_pins'].items():
  if f in result:assert result[f]==h,('pin override',f)
  result[f]=h
 for f,h in result.items():assert sha(f)==h,('pin',f)
 return result
def delta(d):
 old=ref(d['template']);new=ref(d['current']);expected=old.read_text()
 for e in d['replacements']:assert e['before']in expected;expected=expected.replace(e['before'],e['after'])
 assert new.read_text()==expected
 assert ref(d['diff']).read_text()==''.join(difflib.unified_diff(old.read_text().splitlines(True),expected.splitlines(True),fromfile=str(old),tofile=str(new)))
 if new.suffix=='.py':ast.parse(expected)
 return old,new
def source_actual(recipe,live=False):
 plan,c,p=inputs(recipe);reviewer=ref(plan['actual_source_reviewer']);t=Path(tempfile.mkdtemp(prefix='conleche-force-source-abi-'));out=t/'report.json'
 command=[sys.executable,str(reviewer),'--output',str(out)]+(['--live-readback']if live else [])
 run=subprocess.run(command,capture_output=True,text=True,timeout=180);assert run.returncode==0,(run.stdout,run.stderr)
 report=load(out)
 if live:assert sha(out)==plan['actual_source_report']['sha256']=='7c81b661d4d203bf24319c70cbc1e06db480b0937f23fe266b01a134b06aa32e'
 assert report['status']=='force_actual_source_and_abi_passed_no_theorem_initializer'and report['baseline_units']==433
 return report
def static(recipe,live=False):
 plan,c,p=inputs(recipe);cb=load(ref(c['base_proposal']));pb=load(ref(p['base_proposal']));sq=load(ref(plan['source_proposal']))
 assert c['limits']==cb['limits']==CL and p['limits']==PL
 assert pb['limits']==dict(PL,prelaunch_free_kib=6291456)
 allpins=pins(c,cb)
 for f,h in pins(p,pb).items():
  if f in allpins:assert allpins[f]==h
  allpins[f]=h
 original=Path(sq['source']['path']).read_text();terms=re.findall(r'(?m)^let (SOURCE_\w+) = prove\s*\(\s*`([^`]*)`',original)
 assert len(terms)==11 and [{'name':'Source_actual_promise_force.'+n,'text':t,'sha256':hashlib.sha256(t.encode()).hexdigest()}for n,t in terms]==plan['literal_conclusions']
 assert not re.search(r'\b(new_axiom|mk_thm|CHEAT_TAC|Obj\.magic)\b',original)
 assert len(c['controls'])==len(plan['control_sources'])==3
 for control,change in zip(c['controls'],plan['control_sources']):
  before,after=delta(change);assert control['source']==change['current']and control['template']==change['template']
  text=after.read_text()
  assert 'List.length actual <> 3'in text and 'Native_core_audit.native_core_expected_axioms'in text
  assert 'not (List.for_all (fun th -> hyp th = []) (definitions ()))'in text
  assert 'not (List.for_all (fun th -> hyp th = []) (basic_rewrites ()))'in text
  assert 'Native_session_entry.'not in text and not re.search(r'\b(new_axiom|mk_thm|CHEAT_TAC|Obj\.magic)\b',text)
  if control['kind']=='export-audit':
   expected='let native_promise_force_expected = [\n'+''.join('  ('+json.dumps('Source_actual_promise_force.'+n)+', '+json.dumps(t)+');\n'for n,t in terms)+']\n'
   assert text.count(expected)==1 and 'List.length exports <> 11'in text and 'String.compare names) <> 11'in text
   assert 'aconv (concl th) (parse_term expected_text)'in text and 'hyp th <> [] || frees (concl th) <> []'in text
   assert 'Source_actual_promise_force.source_actual_promise_force_theorems'in text
 old,builder=delta(plan['controls_builder_delta']);oldrunner,runner=delta(plan['proof_runner_delta'])
 assert c['builder']==str(builder)and c['builder_sha256']==sha(builder)and p['runner']==str(runner)and p['runner_sha256']==sha(runner)
 # Compiler creation/sampling/deadline/cleanup is identical. Only the receipt label/count follows the new cohort.
 assert builder.read_text()[builder.read_text().index('def host():'):builder.read_text().index('report=dict(status=')]==old.read_text()[old.read_text().index('def host():'):old.read_text().index('report=dict(status=')]
 oldtail=old.read_text()[old.read_text().index('report=dict(status='):].replace('native_live_retained=14','native_live_retained=15').replace('native_promise_protocol_controls_built_not_executed','native_promise_force_controls_built_not_executed')
 assert builder.read_text()[builder.read_text().index('report=dict(status='):]==oldtail
 # The complete writer and all process authentication/timeout/cleanup retain the exact reviewed implementation,
 # apart from log names, receipt count/status and the accepted parent/current-retention metadata.
 before=oldrunner.read_text();after=runner.read_text();assert before[before.index('def write_complete('):before.index('old=d[')]==after[after.index('def write_complete('):after.index('old=d[')]
 afterbody=after[after.index('def record_new('):]
 oldbody=before[before.index('def record_new('):].replace('NATIVE STATIC FOURTH32','__OLD_FORCE_PARENT_MARKER__').replace('NATIVE PROMISE PROTOCOL','NATIVE PROMISE FORCE').replace('__OLD_FORCE_PARENT_MARKER__','NATIVE PROMISE PROTOCOL').replace('native_promise_protocol_proof_','native_promise_force_proof_').replace('closed_exports=21','closed_exports=11')
 assert afterbody==oldbody
 o=p['overrides'];assert o['old_parent_identity']==sq['selected_parent_identity']and o['old_parent_identity']['pid']==36025
 assert o['expected_exports']==plan['expected_export_names']==['Source_actual_promise_force.'+n for n,t in terms]
 assert o['expected_baseline_units']==sorted(sq['selected_baseline_units']+plan['new_units'])and len(o['expected_baseline_units'])==437
 assert len(set(o['expected_baseline_units']))==437 and not set(plan['new_units'])&set(sq['selected_baseline_units'])
 assert o['uninitialized_globals_excluded_from_load_requirements']==sq['forbidden_required_initialized_globals']and len(o['uninitialized_globals_excluded_from_load_requirements'])==13
 assert o['new_parent_uninitialized_globals_for_future_admission']==sq['forbidden_required_initialized_globals']+['Native_promise_force_server']
 assert len(o['nonce'])==48 and re.fullmatch('[0-9a-f]{48}',o['nonce'])and o['nonce']==plan['nonce']
 request='\t'.join(o['load_objects'])+'\n';assert o['request_bytes']==len(request.encode())and o['request_sha256']==hashlib.sha256(request.encode()).hexdigest()
 assert ref(plan['native_boundary'])==Path(o['queue_boundary_verifier'])and sha(o['queue_boundary_verifier'])==o['queue_boundary_verifier_sha256']
 source=load(ref(plan['actual_source_receipt']))['new_source_outputs'][0];proto=load(ref(sq['protocol_source_receipt']))['new_source_outputs'][0]
 assert o['load_objects']==[str(Path(c['build_directory'])/'native_promise_force_admission.cmo'),source['cmo'],str(Path(c['build_directory'])/'native_promise_force_export_audit.cmo'),str(Path(c['build_directory'])/'native_promise_force_server.cmo')]
 assert c['actual_source_receipt']==plan['actual_source_receipt']and c['accepted_protocol_self_crc']==proto['self_crc']and c['accepted_protocol_directory']==str(Path(proto['cmi']).parent)
 assert c['available_globals']==sorted(set(sq['available_globals'])|{source['unit']})and c['parent_identity']==o['old_parent_identity']
 assert c['forbidden_required_initialized_globals']==sq['forbidden_required_initialized_globals']
 assert c['active_preservation']['reviewer']==sq['current_boundary']['reviewer']['path']and c['active_preservation']['expected_report_sha256']==sq['current_boundary']['expected_report']['sha256']
 expected=dict(cb['expected_interface_crcs']);expected[proto['unit']]=proto['self_crc'];expected[source['unit']]=source['self_crc'];oldsrc=load(cb['actual_fresh_source_build'])['new_source_outputs'][0]
 selected=[];count=0
 for control,old in zip(c['controls'],cb['new_sources']):
  command=[arg.replace(cb['build_directory'],c['build_directory']).replace(str(Path(oldsrc['cmo']).parent),str(Path(source['cmo']).parent)).replace('native_promise_protocol_','native_promise_force_')for arg in old['command']]
  command=command[:1]+['-I',c['accepted_protocol_directory']]+command[1:];assert command==control['command']
  dirs=[Path(command[i+1])for i,x in enumerate(command)if x=='-I']
  for unit in ['Hol_fast','Con_leche','Source_actual_promise_protocol','Source_actual_promise_force','Native_core_audit','Native_foundation_export_audit','Unix','Dynlink']:
   path=next(d/(unit.lower()+'.cmi')for d in dirs if(d/(unit.lower()+'.cmi')).exists());assert sha(path)==allpins[str(path)]
   if unit==source['unit']:assert str(path)==source['cmi']
   if unit==proto['unit']:assert str(path)==proto['cmi']
   text=subprocess.check_output([cb['ocamlobjinfo'],str(path)],text=True,timeout=15);imports={n:h for h,n in CRC.findall(text)}
   for n,h in imports.items():assert expected[n]==h,(unit,n);count+=1
   item=dict(unit=unit,path=str(path),sha256=sha(path),self_crc=imports[unit])
   if item not in selected:selected.append(item)
 actual=source_actual(recipe,live)
 for f in recipe['future_exclusive_paths']:assert not Path(f).exists(),('already used',f)
 return dict(status='force_controls_then_one_proof_static_passed_no_execution',pins=len(allpins),selected_crc_comparisons=count,selected_providers=selected,source_actual=actual,exact11_expected_conclusions=True,exact_three_axioms_and_closed_definitions=True,controls_limits=CL,proof_limits=PL,parent433_to437=True,current15_preserved=True,one_controls_build_one_proof_no_source_rebuild=True,no_compiler_proof_fifo_signal_or_parent_action=True)
def controls_actual(recipe,path,wrapper):
 plan,c,p=inputs(recipe);b=load(ref(c['base_proposal']));cp=load(path);w=load(wrapper);sq=load(ref(plan['source_proposal']));source=load(ref(plan['actual_source_receipt']))['new_source_outputs'][0];proto=load(ref(sq['protocol_source_receipt']))['new_source_outputs'][0]
 assert w['helper_exit_code']==0 and w['helper_reaped']and w['remaining_helper_group']==[]and w['exception']is None and w['helper_group_readback_error']is None
 assert sha(w['raw_checkpoint'])==w['raw_checkpoint_sha256']==w['durable_checkpoint_sha256']==sha(path)and sha(w['stdoutstderr'])==w['stdoutstderr_sha256']
 assert cp['status']=='native_promise_force_controls_built_not_executed'and cp['kernel_or_session_not_executed']and cp['native_live_retained']==15
 assert sha(cp['preservation_readback'])==cp['preservation_readback_sha256']==c['active_preservation']['expected_report_sha256']
 for f,h in cp['artifacts'].items():assert sha(f)==h
 assert len(cp['commands'])==len(cp['new_source_outputs'])==3
 for ctrl,cmd,v in zip(c['controls'],cp['commands'],cp['new_source_outputs']):
  assert cmd['command']==ctrl['command']and cmd['passed']and cmd['exit_code']==0 and cmd['remaining_group']==cmd['cleanup']==[]and cmd['guard_stop']is None and cmd['exception']is None
  assert cmd['prelaunch_free_floor_kib']==3145728 and cmd['deadline_seconds']==30 and cmd['group_rss_cap_kib']==1048576 and cmd['minimum_free_kib']>=2097152 and cmd['minimum_free_percent']>=20
  assert sha(cmd['log'])==cmd['log_sha256']and v['unit']==ctrl['unit']and dict(path=v['source'],sha256=v['source_sha256'])==ctrl['source']
 module=L/'hol-native-promise-protocol-call-complete-recipe-validate-v1.py';assert sha(module)=='c64aba94f5917cc000de69aaf00eeaccab59b891473e3efb0f4336d4ed38eede'
 spec=importlib.util.spec_from_file_location('accepted_abi_reader',module);v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)
 expected=dict(b['expected_interface_crcs']);expected[proto['unit']]=proto['self_crc'];expected[source['unit']]=source['self_crc'];forbidden=set(c['forbidden_required_initialized_globals'])
 count,details=v.objects_validate(b,cp['new_source_outputs'],expected,forbidden)
 assert cp['new_source_outputs'][1]['imports'][source['unit']]==source['self_crc']
 ordered=[cp['new_source_outputs'][0],source,cp['new_source_outputs'][1],cp['new_source_outputs'][2]];available=set(sq['available_globals'])
 assert [o['cmo']for o in ordered]==p['overrides']['load_objects']
 for o in ordered:
  required=set(o['descriptor']['required_initializers']+o['descriptor']['relocation_get_compunits'])
  if o['unit']==source['unit']:required|={'Con_leche','Source_actual_promise_protocol'}
  assert o['unit']not in available and required<=available and not required&forbidden,(o['unit'],required-available)
  available.add(o['unit'])
 assert sorted(available|forbidden)==p['overrides']['expected_baseline_units']
 return dict(status='force_controls_actual_ABI_and_ordered_globals_passed_no_proof',receipt_sha256=sha(path),crc_comparisons=count,outputs=details,ordered_globals433_to437=True,source_self_crc=source['self_crc'],exact11_conclusion_auditor=True,controls_limits=CL,proof_limits=PL)
def derivative(template,actual,extra):
 assert set(template)==set(actual)and all(actual[k]==template[k]for k in template if k!='additional_pins')
 expected=dict(template['additional_pins'])
 for p,h in extra.items():
  if p in expected:assert expected[p]==h
  expected[p]=h
 assert actual['additional_pins']==expected
 for p,h in expected.items():assert sha(p)==h
 return True
