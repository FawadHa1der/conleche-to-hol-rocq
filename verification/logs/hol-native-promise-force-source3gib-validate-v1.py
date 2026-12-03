"""Fail-closed validation for one source, three controls and one diagnostic proof.
Read-only metadata/ABI inspection; this module never compiles or submits a request.
"""
from pathlib import Path
import ast,copy,difflib,hashlib,importlib.util,json,re,stat,subprocess,sys,tempfile
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 p=Path(p).resolve(strict=True);assert stat.S_ISREG(p.lstat().st_mode)
 return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p):return json.loads(Path(p).read_text())
def ref(e):assert sha(e['path'])==e['sha256'];return Path(e['path'])
CL=dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=3145728)
SL=dict(CL)
PL=dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=4194304)
CRC=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M)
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
def additions_allowed(template,actual,extra):
 assert set(template)==set(actual)and all(actual[k]==template[k]for k in template if k!='additional_pins')
 expected=dict(template['additional_pins'])
 for path,h in extra.items():
  if path in expected:assert expected[path]==h
  expected[path]=h
 assert actual['additional_pins']==expected
 for path,h in expected.items():assert sha(path)==h
 return True
def controls_derivative(template,actual,receipt,extra):
 t=copy.deepcopy(template);assert t['actual_source_receipt']==dict(path=str(receipt),sha256=None)
 t['actual_source_receipt']['sha256']=sha(receipt)
 return additions_allowed(t,actual,extra)
def inputs(recipe,actual=False):
 for f,h in recipe['files'].items():assert sha(f)==h,('recipe pin',f)
 plan=load(ref(recipe['plan']));c=load(ref(plan['controls_template']));p=load(ref(plan['proof_template']))
 if actual:
  c=load(recipe['future_controls_proposal']);assert c['actual_source_receipt']==dict(path=plan['future_source_receipt'],sha256=sha(plan['future_source_receipt']))
  plan=dict(plan,actual_source_receipt=c['actual_source_receipt'])
 return plan,c,p
def boundary(recipe):
 plan,c,p=inputs(recipe);sq=load(ref(plan['source_proposal']));d=sq['current_boundary'];t=Path(tempfile.mkdtemp(prefix='force-residual-readonly-'));out=t/'report.json'
 run=subprocess.run([sys.executable,str(ref(d['reviewer'])),'--output',str(out)],capture_output=True,text=True,timeout=180)
 assert run.returncode==0,(run.stdout,run.stderr)
 assert sha(out)==d['expected_report']['sha256'];parents=load(out)
 assert parents['native_count']==15 and parents['linux_terminal_count']==48 and parents['force_executed_failure_count']==4
 assert any(e['identity']==sq['selected_parent_identity']and e['baseline_units']==433 for e in parents['native_parents'])
 return parents
def source_actual(recipe,live=False):
 plan,c,p=inputs(recipe);reviewer=ref(recipe['source_artifact_reviewer']);t=Path(tempfile.mkdtemp(prefix='force-residual-source-abi-'));out=t/'report.json'
 run=subprocess.run([sys.executable,str(reviewer),'--output',str(out)]+(['--live-readback']if live else []),capture_output=True,text=True,timeout=180)
 assert run.returncode==0,(run.stdout,run.stderr);report=load(out)
 assert report['status']=='force_actual_source_and_abi_passed_no_theorem_initializer'and report['baseline_units']==433
 return report
def static(recipe,live=False):
 plan,c,p=inputs(recipe);sq=load(ref(plan['source_proposal']));sb=load(ref(sq['base_proposal']));cb=load(ref(c['base_proposal']));pb=load(ref(p['base_proposal']))
 assert sq['limits']==SL and c['limits']==cb['limits']==CL and p['limits']==PL and pb['limits']==dict(PL,prelaunch_free_kib=6291456)
 allpins={}
 for q,b in [(sq,sb),(c,cb),(p,pb)]:
  for path,h in pins(q,b).items():
   if path in allpins:assert allpins[path]==h
   allpins[path]=h
 oldsq=load(ref(plan['original_source_proposal']));oldc=load(ref(plan['original_controls_proposal']));oldp=load(ref(plan['original_proof_template']))
 # The original source compile monitor/env/ABI reader is byte-identical; only its proposal filename changes.
 for key,name in [('source_builder_delta','builder'),('controls_builder_delta','builder'),('proof_runner_delta','runner')]:
  old,new=delta(plan[key]);assert len(plan[key]['replacements'])==(5 if key=='source_builder_delta'else 1)
  q={'source_builder_delta':sq,'controls_builder_delta':c,'proof_runner_delta':p}[key]
  assert str(new)==q[name]and sha(new)==q[name+'_sha256']
 delta(plan['native_boundary_delta']);delta(load(ref(recipe['source_artifact_delta'])))
 expected_command=[arg.replace(oldsq['build_directory'],sq['build_directory'])for arg in oldsq['command']]
 assert sq['command']==expected_command and sq['selected_parent_identity']==oldsq['selected_parent_identity']and sq['selected_parent_identity']['pid']==36025
 assert sq['selected_baseline_units']==oldsq['selected_baseline_units']and len(sq['selected_baseline_units'])==433
 assert sq['available_globals']==oldsq['available_globals']and len(sq['available_globals'])==420
 assert sq['forbidden_required_initialized_globals']==oldsq['forbidden_required_initialized_globals']and len(sq['forbidden_required_initialized_globals'])==13
 repair=load(ref(plan['source_repair_plan']));old=ref(repair['original_source']).read_text();source=ref(sq['source']).read_text()
 assert repair['new_source']==sq['source']and old.count(repair['old_body'])==source.count(repair['new_body'])==1
 assert old.replace(repair['old_body'],repair['new_body'])==source
 assert repair['unchanged_other_proof_bodies']==10 and repair['statement_count']==11 and repair['definitions_export_names_order_unchanged']
 ref(repair['accepted_read_provider'])
 target=ref(repair['prior_target']).read_text();checkpoint=load(ref(repair['prior_checkpoint']))
 assert checkpoint['guard_stop']is None and checkpoint['cleanup']==[]and checkpoint['elapsed_seconds']<180
 assert 'Source_actual_promise_force.SOURCE_FORCE_ABANDONED_GET'in target and 'solve_goal: Too deep'in target
 assert repair['new_body'].count('DISJ2_TAC')==4 and repair['new_body'].count('DISJ1_TAC')==1 and repair['new_body'].count('EXISTS_TAC')==3
 assert 'EXISTS_TAC `([],[]):source_promise_payload`'in repair['new_body']and 'ASM_REWRITE_TAC[SOURCE_PROMISE_READ]'in repair['new_body']
 assert not re.search(r'\b(ASM_MESON_TAC|MESON_TAC|METIS_TAC)\b',repair['new_body'])
 terms=re.findall(r'(?m)^let (SOURCE_\w+) = prove\s*\(\s*`([^`]*)`',source)
 assert len(terms)==11 and [{'name':'Source_actual_promise_force.'+n,'text':t,'sha256':hashlib.sha256(t.encode()).hexdigest()}for n,t in terms]==plan['literal_conclusions']
 assert not re.search(r'\b(new_axiom|mk_thm|CHEAT_TAC|Obj\.magic)\b',source)
 assert 'print_goal'not in source and 'ASM_REWRITE_TAC[SOURCE_PROMISE_READ]'in repair['new_body']
 proto=load(ref(sq['protocol_source_receipt']))['new_source_outputs'][0];expected=dict(sb['expected_interface_crcs']);expected[proto['unit']]=proto['self_crc']
 assert c['actual_source_receipt']==dict(path=plan['future_source_receipt'],sha256=None)
 assert c['available_globals']==sorted(set(sq['available_globals'])|{'Source_actual_promise_force'})and c['parent_identity']==sq['selected_parent_identity']
 assert c['accepted_protocol_self_crc']==proto['self_crc']and c['accepted_protocol_directory']==str(Path(proto['cmi']).parent)
 assert c['forbidden_required_initialized_globals']==sq['forbidden_required_initialized_globals']
 assert c['active_preservation']['reviewer']==sq['current_boundary']['reviewer']['path']and c['active_preservation']['expected_report_sha256']==sq['current_boundary']['expected_report']['sha256']
 for ctrl,oldctrl,d in zip(c['controls'],oldc['controls'],plan['control_sources']):
  before,after=delta(d);assert ctrl['source']==d['current']and ctrl['template']==d['template']
  text=after.read_text();assert 'Native_session_entry.'not in text and not re.search(r'\b(new_axiom|mk_thm|CHEAT_TAC|Obj\.magic)\b',text)
  assert 'List.length actual <> 3'in text and 'Native_core_audit.native_core_expected_axioms'in text
  assert 'not (List.for_all (fun th -> hyp th = []) (definitions ()))'in text and 'not (List.for_all (fun th -> hyp th = []) (basic_rewrites ()))'in text
  assert ctrl['command']==[arg.replace(oldc['build_directory'],c['build_directory']).replace(oldsq['build_directory'],sq['build_directory'])for arg in oldctrl['command']]
  if ctrl['kind']=='export-audit':
   assert before.read_bytes()==after.read_bytes()
   wanted='let native_promise_force_expected = [\n'+''.join('  ('+json.dumps('Source_actual_promise_force.'+n)+', '+json.dumps(t)+');\n'for n,t in terms)+']\n'
   assert wanted in text and 'List.length exports <> 11'in text and 'String.compare names) <> 11'in text
   assert 'aconv (concl th) (parse_term expected_text)'in text and 'hyp th <> [] || frees (concl th) <> []'in text
   assert 'Source_actual_promise_force.source_actual_promise_force_theorems'in text
 o=p['overrides'];old_o=oldp['overrides'];changed={'request_directory','new_session_directory','nonce','load_objects','request_sha256','request_bytes','queue_boundary_verifier','queue_boundary_verifier_sha256','retained_parents_verifier','retained_parents_verifier_sha256','old_idle_verifier'}
 assert set(o)==set(old_o)and all(o[k]==old_o[k]for k in o if k not in changed)
 assert o['old_parent_identity']==sq['selected_parent_identity']and o['expected_exports']==plan['expected_export_names']
 assert o['expected_baseline_units']==sorted(sq['selected_baseline_units']+plan['new_units'])and len(set(o['expected_baseline_units']))==437
 assert len(o['nonce'])==48 and re.fullmatch('[0-9a-f]{48}',o['nonce'])and o['nonce']==plan['nonce']
 assert o['request_directory']==plan['request_directory']and o['new_session_directory']==plan['new_session_directory']
 assert ref(plan['native_boundary'])==Path(o['queue_boundary_verifier'])and sha(o['queue_boundary_verifier'])==o['queue_boundary_verifier_sha256']
 assert o['retained_parents_verifier']==sq['current_boundary']['reviewer']['path']and o['retained_parents_verifier_sha256']==sq['current_boundary']['reviewer']['sha256']
 assert o['load_objects']==[str(Path(c['build_directory'])/'native_promise_force_admission.cmo'),str(Path(sq['build_directory'])/'source_actual_promise_force.cmo'),str(Path(c['build_directory'])/'native_promise_force_export_audit.cmo'),str(Path(c['build_directory'])/'native_promise_force_server.cmo')]
 request='\t'.join(o['load_objects'])+'\n';assert o['request_bytes']==len(request.encode())and o['request_sha256']==hashlib.sha256(request.encode()).hexdigest()
 selected=[];count=0
 for command in [sq['command']]+[x['command']for x in c['controls']]:
  dirs=[Path(command[i+1])for i,x in enumerate(command)if x=='-I']
  for unit in ['Hol_fast','Con_leche','Source_actual_promise_protocol','Native_core_audit','Native_foundation_export_audit','Unix','Dynlink','Stdlib__Format']:
   path=next(d/(unit.lower()+'.cmi')for d in dirs if(d/(unit.lower()+'.cmi')).exists());assert sha(path)==allpins[str(path)]
   if unit==proto['unit']:assert str(path)==proto['cmi']
   text=subprocess.check_output([sb['ocamlobjinfo'],str(path)],text=True,timeout=15);imports={n:h for h,n in CRC.findall(text)}
   for n,h in imports.items():assert expected[n]==h,(unit,n);count+=1
   item=dict(unit=unit,path=str(path),sha256=sha(path),self_crc=imports[unit])
   if item not in selected:selected.append(item)
 assert 'Stdlib__Format'in sq['available_globals']
 for f in recipe['future_exclusive_paths']:assert not Path(f).exists(),('already used',f)
 parents=boundary(recipe)if live else None
 return dict(status='force_source3GiB_controls_and_one_proof_static_passed_no_execution',pins=len(allpins),selected_crc_comparisons=count,selected_providers=selected,current15=parents,source_limits=SL,controls_limits=CL,proof_limits=PL,exact11_statements_and_other10_bodies_unchanged=True,direct_Get_constructor_witnesses_and_abandoned_read=True,exact_three_axioms_and11_expected_conclusions=True,only_actual_receipt_hash_and_additive_pins_materialized=True,no_compiler_proof_fifo_signal_or_parent_action=True)
def controls_actual(recipe,path,wrapper):
 plan,c,p=inputs(recipe,actual=True);b=load(ref(c['base_proposal']));cp=load(path);w=load(wrapper);sq=load(ref(plan['source_proposal']));source=load(ref(plan['actual_source_receipt']))['new_source_outputs'][0];proto=load(ref(sq['protocol_source_receipt']))['new_source_outputs'][0]
 assert w['helper_exit_code']==0 and w['helper_reaped']and w['remaining_helper_group']==[]and w['exception']is None and w['helper_group_readback_error']is None
 assert sha(w['raw_checkpoint'])==w['raw_checkpoint_sha256']==w['durable_checkpoint_sha256']==sha(path)and sha(w['stdoutstderr'])==w['stdoutstderr_sha256']
 assert cp['proposal_sha256']==sha(recipe['future_controls_proposal'])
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
