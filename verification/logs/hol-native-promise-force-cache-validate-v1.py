"""Read-only cache3 recipe/ABI validation; never compiles or requests HOL work."""
from pathlib import Path
import ast,copy,difflib,hashlib,importlib.util,json,re,stat,subprocess,sys,tempfile
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 p=Path(p).resolve(strict=True);assert stat.S_ISREG(p.lstat().st_mode);return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p):return json.loads(Path(p).read_text())
def ref(x):assert sha(x['path'])==x['sha256'],x;return Path(x['path'])
CL=dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=3145728)
PL=dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=4194304)
CRC=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M)
def pins(q,b):
 d=dict(b['pinned_files'])
 for p,h in q['additional_pins'].items():
  if p in d:assert d[p]==h,('pin override',p)
  d[p]=h
 for p,h in d.items():assert sha(p)==h,p
 return d
def delta(d):
 a=ref(d['template']);b=ref(d['current']);s=a.read_text()
 for x in d['replacements']:assert x['before']in s;s=s.replace(x['before'],x['after'])
 assert b.read_text()==s
 assert ref(d['diff']).read_text()==''.join(difflib.unified_diff(a.read_text().splitlines(True),s.splitlines(True),fromfile=str(a),tofile=str(b)))
 if b.suffix=='.py':ast.parse(s)
 return a,b
def function_ast(path,names):
 tree=ast.parse(Path(path).read_text());return {n.name:ast.dump(n,include_attributes=False)for n in tree.body if isinstance(n,ast.FunctionDef)and n.name in names}
def inputs(recipe,actual=False):
 for p,h in recipe['files'].items():assert sha(p)==h,p
 plan=load(ref(recipe['plan']));c=load(ref(plan['controls_template']));p=load(ref(plan['proof_template']))
 if actual:
  c=load(recipe['future_controls_proposal']);assert c['actual_source_receipt']==dict(path=plan['future_source_receipt'],sha256=sha(plan['future_source_receipt']))
  plan=dict(plan,actual_source_receipt=c['actual_source_receipt'])
 return plan,c,p
def boundary(recipe):
 plan,c,p=inputs(recipe);q=load(ref(plan['source_proposal']));d=q['current_boundary'];tmp=Path(tempfile.mkdtemp(prefix='force-cache-readonly-'));out=tmp/'parents.json'
 r=subprocess.run([sys.executable,str(ref(d['reviewer'])),'--output',str(out)],capture_output=True,text=True,timeout=180)
 assert r.returncode==0,(r.stdout,r.stderr);assert sha(out)==d['expected_report']['sha256'];parents=load(out)
 assert parents['native_count']==16 and parents['linux_terminal_count']==48 and parents['linux_live_count_claimed']==0 and parents['force_executed_failure_count']==4
 assert parents['force_success']['closed_exports']==11 and parents['force_success']['new_parent']==q['selected_parent_identity']
 assert any(x['identity']==q['selected_parent_identity']and x['baseline_units']==437 for x in parents['native_parents'])
 return parents
def static(recipe,live=False):
 plan,c,p=inputs(recipe);s=load(ref(plan['source_proposal']));sb=load(ref(s['base_proposal']));cb=load(ref(c['base_proposal']));pb=load(ref(p['base_proposal']))
 assert s['limits']==c['limits']==cb['limits']==CL and p['limits']==PL and pb['limits']==dict(PL,prelaunch_free_kib=6291456)
 allpins={}
 for q,b in [(s,sb),(c,cb),(p,pb)]:
  for path,h in pins(q,b).items():
   if path in allpins:assert allpins[path]==h
   allpins[path]=h
 for key,q,name in [('source_builder_delta',s,'builder'),('controls_builder_delta',c,'builder'),('proof_runner_delta',p,'runner')]:
  old,new=delta(plan[key]);assert str(new)==q[name]and sha(new)==q[name+'_sha256']
  funcs=['host','group','preflight','run','interrupt','expired','info','descriptor']if name=='builder'else['write_complete','host','rows','identity','complete_lines','present','interrupted','expired','record_new','discover_for_cleanup']
  before=function_ast(old,funcs)
  if name=='runner':before={k:v.replace('NATIVE PROMISE FORCE','NATIVE PROMISE FORCE CACHE').replace('NATIVE PROMISE PROTOCOL','NATIVE PROMISE FORCE')for k,v in before.items()}
  assert before==function_ast(new,funcs),('runtime helper changed',key)
 delta(plan['native_boundary_delta'])
 proto=load(ref(s['protocol_source_receipt']))['new_source_outputs'][0];force=load(ref(s['force_source_receipt']))['new_source_outputs'][0];fp=load(ref(s['force_proof_receipt']));ep=load(ref(s['force_root_endpoint']))
 for o in [proto,force]:
  for k in ['source','cmo','cmi']:assert sha(o[k])==o[k+'_sha256']
 assert fp['closed_exports']==11 and fp['source_axioms']==3 and fp['child_actual_exit_verified']and fp['new_parent_retained']
 assert ep['checkpoint_sha256']==s['force_proof_receipt']['sha256']and ep['baseline_units']==437
 assert s['selected_parent_identity']==fp['new_parent_identity']and s['selected_baseline_units']==fp['new_baseline_units']and len(s['selected_baseline_units'])==437
 assert len(s['forbidden_required_initialized_globals'])==14 and 'Native_promise_force_server'in s['forbidden_required_initialized_globals']
 assert s['available_globals']==sorted(set(s['selected_baseline_units'])-set(s['forbidden_required_initialized_globals']))and len(s['available_globals'])==423
 source=ref(s['source']).read_text();assert s['source']['sha256']=='1980552bdb11d061a2dc8bb2f028cc4dbb647e4618a4690b804e1352341b9d81'
 terms=re.findall(r'(?m)^let (SOURCE_\w+) = prove\s*\(\s*`([^`]*)`',source)
 assert len(terms)==3 and plan['literal_conclusions']==[dict(name='Source_actual_promise_force_cache.'+n,text=t,sha256=hashlib.sha256(t.encode()).hexdigest())for n,t in terms]
 assert not re.search(r'\b(new_axiom|mk_thm|CHEAT_TAC|Obj\.magic|MESON_TAC|ASM_MESON_TAC)\b',source)
 assert set(re.findall(r'^open (\w+);;',source,re.M))=={'Con_leche','Source_actual_promise_protocol','Source_actual_promise_force'}
 assert c['actual_source_receipt']==dict(path=plan['future_source_receipt'],sha256=None)
 assert c['parent_identity']==s['selected_parent_identity']and c['available_globals']==sorted(s['available_globals']+['Source_actual_promise_force_cache'])
 assert c['forbidden_required_initialized_globals']==s['forbidden_required_initialized_globals']
 assert c['accepted_force_directory']==str(Path(force['cmi']).parent)and c['accepted_force_self_crc']==force['self_crc']
 assert c['active_preservation']['reviewer']==s['current_boundary']['reviewer']['path']and c['active_preservation']['expected_report_sha256']==s['current_boundary']['expected_report']['sha256']
 for ctrl,d in zip(c['controls'],plan['control_sources']):
  before,after=delta(d);assert ctrl['source']==d['current'];text=after.read_text()
  assert 'Native_session_entry.'not in text and not re.search(r'\b(new_axiom|mk_thm|CHEAT_TAC|Obj\.magic)\b',text)
  for phrase in ['List.length actual <> 3','Native_core_audit.native_core_expected_axioms','not (List.for_all (fun th -> hyp th = []) (definitions ()))','not (List.for_all (fun th -> hyp th = []) (basic_rewrites ()))']:assert phrase in text
  if ctrl['kind']=='export-audit':
   expected='let native_promise_force_cache_expected = [\n'+''.join('  ('+json.dumps('Source_actual_promise_force_cache.'+n)+', '+json.dumps(t)+');\n'for n,t in terms)+']'
   assert expected in text and 'List.length exports <> 3'in text and 'String.compare names) <> 3'in text
   assert 'aconv (concl th) (parse_term expected_text)'in text and 'hyp th <> [] || frees (concl th) <> []'in text
   assert 'Source_actual_promise_force_cache.source_actual_promise_force_cache_theorems'in text
 o=p['overrides'];assert o['old_parent_identity']==s['selected_parent_identity']and o['old_checkpoint']==s['force_proof_receipt']['path']and o['old_checkpoint_sha256']==s['force_proof_receipt']['sha256']
 assert o['expected_exports']==plan['expected_export_names']and o['expected_baseline_units']==sorted(s['selected_baseline_units']+plan['new_units'])and len(set(o['expected_baseline_units']))==441
 assert re.fullmatch('[0-9a-f]{48}',o['nonce'])and o['nonce']==plan['nonce']
 assert o['new_parent_uninitialized_globals_for_future_admission']==s['forbidden_required_initialized_globals']+['Native_promise_force_cache_server']
 assert o['uninitialized_globals_excluded_from_load_requirements']==s['forbidden_required_initialized_globals']
 assert o['load_objects']==[str(Path(c['build_directory'])/'native_promise_force_cache_admission.cmo'),str(Path(s['build_directory'])/'source_actual_promise_force_cache.cmo'),str(Path(c['build_directory'])/'native_promise_force_cache_export_audit.cmo'),str(Path(c['build_directory'])/'native_promise_force_cache_server.cmo')]
 request='\t'.join(o['load_objects'])+'\n';assert len(request.encode())==o['request_bytes']==692 and hashlib.sha256(request.encode()).hexdigest()==o['request_sha256']
 expected=dict(sb['expected_interface_crcs']);expected.update({proto['unit']:proto['self_crc'],force['unit']:force['self_crc']});selected=[];count=0
 for command in [s['command']]+[x['command']for x in c['controls']]:
  dirs=[Path(command[i+1])for i,a in enumerate(command)if a=='-I']
  for unit in ['Hol_fast','Con_leche','Source_actual_promise_protocol','Source_actual_promise_force','Native_core_audit','Native_foundation_export_audit','Unix','Dynlink','Stdlib__Format']:
   f=next(d/(unit.lower()+'.cmi')for d in dirs if(d/(unit.lower()+'.cmi')).exists());assert sha(f)==allpins[str(f)]
   if unit==force['unit']:assert str(f)==force['cmi']
   text=subprocess.check_output([sb['ocamlobjinfo'],str(f)],text=True,timeout=15);im={n:h for h,n in CRC.findall(text)}
   for n,h in im.items():assert expected[n]==h,(unit,n);count+=1
   item=dict(unit=unit,path=str(f),sha256=sha(f),self_crc=im[unit])
   if item not in selected:selected.append(item)
 for f in recipe['future_exclusive_paths']:assert not Path(f).exists(),('used path',f)
 parents=boundary(recipe)if live else None
 return dict(status='cache3_fixed_recipe_static_passed_no_execution',pins=len(allpins),selected_crc_comparisons=count,selected_providers=selected,current16=parents,literal_source_sha256=s['source']['sha256'],exact3_expected_conclusions=True,exact_three_axioms=True,source_limits=CL,controls_limits=CL,proof_limits=PL,compiler_runtime_function_AST_unchanged=True,only_actual_receipt_hash_and_additive_pins_materialized=True,no_compiler_proof_fifo_signal_or_parent_action=True)
def additions_allowed(t,a,extra):
 assert set(t)==set(a)and all(a[k]==t[k]for k in t if k!='additional_pins');e=dict(t['additional_pins'])
 for p,h in extra.items():
  if p in e:assert e[p]==h
  e[p]=h
 assert a['additional_pins']==e
 for p,h in e.items():assert sha(p)==h
 return True
def controls_derivative(t,a,receipt,extra):
 t=copy.deepcopy(t);assert t['actual_source_receipt']==dict(path=str(receipt),sha256=None);t['actual_source_receipt']['sha256']=sha(receipt);return additions_allowed(t,a,extra)
def abi_reader():
 path=L/'hol-native-promise-protocol-call-complete-recipe-validate-v1.py';assert sha(path)=='c64aba94f5917cc000de69aaf00eeaccab59b891473e3efb0f4336d4ed38eede'
 spec=importlib.util.spec_from_file_location('accepted_abi_reader',path);v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v);return v

def receipt_check(path,wrapper,proposal,commands,units):
 cp=load(path);w=load(wrapper)
 assert w['helper_exit_code']==0 and w['helper_reaped']and w['remaining_helper_group']==[]and w['exception']is None and w['helper_group_readback_error']is None
 assert sha(w['raw_checkpoint'])==w['raw_checkpoint_sha256']==w['durable_checkpoint_sha256']==sha(path)and sha(w['stdoutstderr'])==w['stdoutstderr_sha256']
 assert cp['proposal_sha256']==sha(proposal)and cp['kernel_or_session_not_executed']and cp['native_live_retained']==16
 for f,h in cp['artifacts'].items():assert sha(f)==h
 assert len(cp['commands'])==len(cp['new_source_outputs'])==len(commands)==len(units)
 for cmd,want,o,unit in zip(cp['commands'],commands,cp['new_source_outputs'],units):
  assert cmd['command']==want and cmd['passed']and cmd['exit_code']==0 and cmd['remaining_group']==cmd['cleanup']==[]and cmd['guard_stop']is None and cmd['exception']is None
  assert cmd['prelaunch_free_floor_kib']==3145728 and cmd['deadline_seconds']==30 and cmd['group_rss_cap_kib']==1048576 and cmd['minimum_free_kib']>=2097152 and cmd['minimum_free_percent']>=20 and cmd['seconds']<=30 and cmd['peak_group_rss_kib']<=1048576
  assert sha(cmd['log'])==cmd['log_sha256']and o['unit']==unit
 return cp
def expected_imports(s,b):
 expected=dict(b['expected_interface_crcs'])
 for key in ['protocol_source_receipt','force_source_receipt']:
  o=load(ref(s[key]))['new_source_outputs'][0];expected[o['unit']]=o['self_crc']
 return expected
def source_actual(recipe,live=False):
 plan,c,p=inputs(recipe);s=load(ref(plan['source_proposal']));b=load(ref(s['base_proposal']));cp=receipt_check(s['future_receipt'],s['future_wrapper'],plan['source_proposal']['path'],[s['command']],['Source_actual_promise_force_cache'])
 assert cp['status']=='native_promise_force_cache_source_built_not_executed'and sha(cp['failed_boundary_readback'])==cp['failed_boundary_readback_sha256']==s['current_boundary']['expected_report']['sha256']
 o=cp['new_source_outputs'][0];assert dict(path=o['source'],sha256=o['source_sha256'])==s['source']
 count,details=abi_reader().objects_validate(b,[o],expected_imports(s,b),set(s['forbidden_required_initialized_globals']))
 required=set(o['descriptor']['required_initializers']+o['descriptor']['relocation_get_compunits'])
 assert required<=set(s['available_globals'])and o['unit']not in s['selected_baseline_units']and {'Source_actual_promise_force','Source_actual_promise_protocol'}<=required
 assert {'Con_leche','Source_actual_promise_force','Source_actual_promise_protocol'}<=set(s['available_globals'])
 parents=boundary(recipe)if live else None
 return dict(status='cache3_actual_source_ABI_passed_no_initializer',receipt_sha256=sha(s['future_receipt']),wrapper_sha256=sha(s['future_wrapper']),crc_comparisons=count,outputs=details,required_globals=sorted(required),selected_parent=s['selected_parent_identity'],baseline_units=437,current16=parents,exact_source_sha256=s['source']['sha256'],theorems_not_yet_executed=True)
def controls_actual(recipe,path,wrapper):
 plan,c,p=inputs(recipe,actual=True);s=load(ref(plan['source_proposal']));b=load(ref(c['base_proposal']));cp=receipt_check(path,wrapper,recipe['future_controls_proposal'],[x['command']for x in c['controls']],[x['unit']for x in c['controls']])
 assert cp['status']=='native_promise_force_cache_controls_built_not_executed'and sha(cp['preservation_readback'])==cp['preservation_readback_sha256']==c['active_preservation']['expected_report_sha256']
 for ctrl,o in zip(c['controls'],cp['new_source_outputs']):assert dict(path=o['source'],sha256=o['source_sha256'])==ctrl['source']
 source=load(ref(plan['actual_source_receipt']))['new_source_outputs'][0];expected=expected_imports(s,b);expected[source['unit']]=source['self_crc']
 count,details=abi_reader().objects_validate(b,cp['new_source_outputs'],expected,set(s['forbidden_required_initialized_globals']))
 assert cp['new_source_outputs'][1]['imports'][source['unit']]==source['self_crc']
 ordered=[cp['new_source_outputs'][0],source,cp['new_source_outputs'][1],cp['new_source_outputs'][2]];available=set(s['available_globals']);forbidden=set(s['forbidden_required_initialized_globals'])
 assert [o['cmo']for o in ordered]==p['overrides']['load_objects']
 for o in ordered:
  required=set(o['descriptor']['required_initializers']+o['descriptor']['relocation_get_compunits'])
  if o['unit']==source['unit']:required|={'Con_leche','Source_actual_promise_force','Source_actual_promise_protocol'}
  assert o['unit']not in available and required<=available and not required&forbidden,(o['unit'],required-available)
  available.add(o['unit'])
 assert sorted(available|forbidden)==p['overrides']['expected_baseline_units']
 return dict(status='cache3_actual_controls_ABI_ordered437_to441_passed_no_proof',receipt_sha256=sha(path),crc_comparisons=count,outputs=details,source_self_crc=source['self_crc'],exact3_conclusion_auditor=True,controls_limits=CL,proof_limits=PL)
