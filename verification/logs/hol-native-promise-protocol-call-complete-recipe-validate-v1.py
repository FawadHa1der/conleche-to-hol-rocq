"""Read-only validators for one fixed source -> controls -> proof recipe.
No compiler, HOL initializer, FIFO, signal, daemon or parent mutation.
"""
from pathlib import Path
import ast,difflib,hashlib,importlib.util,json,re,subprocess,sys,tempfile
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def load(p):return json.loads(Path(p).read_text())
def ref(v):
 p=Path(v['path']);assert sha(p)==v['sha256'],p
 return p
def pins(q,b):
 p=dict(b['pinned_files'])
 for f,h in q['additional_pins'].items():
  if f in p:assert p[f]==h,('pin override',f)
  p[f]=h
 for f,h in p.items():assert sha(f)==h,('changed pin',f)
 return p
def inputs(recipe):
 for f,h in recipe['files'].items():assert sha(f)==h,('recipe pin',f)
 i=load(ref(recipe['inputs']));s=load(ref(i['source_proposal']));c=load(ref(i['controls_template']));p=load(ref(i['proof_template']))
 return i,s,c,p
SL=dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
CL=dict(SL,prelaunch_free_kib=3145728)
PL=dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=4194304)
TERMS=re.compile(r'(?m)^let (SOURCE_\w+) = prove\s*\(\s*`([^`]*)`')
CRC=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M)
def static(recipe,live=False):
 i,s,c,p=inputs(recipe);sb=load(ref(s['base_proposal']));cb=load(ref(c['base_proposal']));pb=load(ref(p['base_proposal']))
 assert s['limits']==sb['limits']==SL and c['limits']==cb['limits']==CL and p['limits']==PL
 assert pb['limits']==dict(PL,prelaunch_free_kib=6291456)
 assert ref(i['proof_admission_policy'])==L/'hol-native-promise-protocol-proof-4gib-plan-v1.json'
 assert ref(s['base_proposal'])==L/'hol-native-promise-protocol-build-proposal-v4.json'
 assert ref(c['base_proposal'])==L/'hol-native-promise-protocol-controls-build-proposal-v3.json'
 assert ref(p['base_proposal'])==L/'hol-native-promise-protocol-proof-proposal-v2.json'
 allpins={}
 for q,b in [(s,sb),(c,cb),(p,pb)]:
  for f,h in pins(q,b).items():
   if f in allpins:assert allpins[f]==h
   allpins[f]=h
 # The source helper retains its entire command/monitor/cleanup body.
 src=Path(s['builder']);prior=ref(i['source_builder_template']);ast.parse(src.read_text())
 expected=prior.read_text().replace('hol-native-promise-protocol-build-proposal-v12.json','hol-native-promise-protocol-build-proposal-v13.json').replace('Exact reviewed nine-failure suffix','Exact reviewed ten-executed-failure suffix').replace('conleche-promise-drive-history-compile-boundary-','conleche-promise-call-complete-compile-boundary-').replace("len(boundary['complete_failed_request_chain'])==9","len(boundary['complete_failed_request_chain'])==10")
 assert src.read_text()==expected and sha(src)==s['builder_sha256']
 assert src.read_text()[src.read_text().index('initial=preflight()'):]==prior.read_text()[prior.read_text().index('initial=preflight()'):]
 assert ref(i['source_builder_diff']).read_text()==''.join(difflib.unified_diff(prior.read_text().splitlines(True),expected.splitlines(True),fromfile=str(prior),tofile=str(src)))
 repair=load(ref(i['source_plan']));old=ref(repair['original_source']).read_text();new=ref(repair['new_source']).read_text()
 assert s['source']==repair['new_source'] and new==old.replace(repair['old_target_block'],repair['new_target_block'],1)
 assert repair['old_target_block'].split('`')[1]==repair['new_target_block'].split('`')[1]
 assert repair['new_target_block'].startswith('let SOURCE_PROMISE_CALL_COMPLETE = prove')
 assert repair['new_target_block']==repair['old_target_block'].replace(repair['old_fragment'],repair['new_fragment'],1)
 assert repair['new_fragment']=='''  REWRITE_TAC[UNWIND_THM1;UNWIND_THM2] THEN
  ASM_REWRITE_TAC[SOURCE_PROMISE_CELLS;SOURCE_PROMISE_MUTEX;SOURCE_PROMISE_THREADS;
    SOURCE_PROMISE_REPLACE] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]'''
 core=ref(repair['retained_core_source']).read_text()
 assert [e['name']for e in repair['retained_core_exact_excerpts']]==['UNWIND_THM1','UNWIND_THM2']
 for e in repair['retained_core_exact_excerpts']:
  pos=core.index(e['exact_text']);assert core.count('\n',0,pos)+1==e['start_line'] and core.count('\n',0,pos+len(e['exact_text']))+1==e['end_line']
 terms=TERMS.findall(new);assert terms==TERMS.findall(old)and len(terms)==21
 assert 'MESON'not in repair['new_target_block']and '[SOURCE PROMISE TICK_GOOD RESIDUAL]'not in new
 assert not re.search(r'\b(new_axiom|mk_thm|CHEAT_TAC|Obj\.magic)\b',new)
 assert ref(repair['exact_source_diff']).read_text()==''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile=repair['original_source']['path'],tofile=repair['new_source']['path']))
 # Fresh controls change only fixed nonce/request/session literals; auditor source exact.
 op=load(ref(i['previous_controls_plan']));o=p['overrides'];assert len(o['nonce'])==48 and re.fullmatch('[0-9a-f]{48}',o['nonce'])and o['nonce']!=op['nonce']
 assert o['request_directory']!=op['request_directory']and o['new_session_directory']!=op['new_session_directory']
 assert c['actual_source_receipt']is None and i['controls_allowed_actual_fields']==['actual_source_receipt','additional_pins']and i['proof_allowed_actual_fields']==['additional_pins']
 expected_terms=[('Source_actual_promise_protocol.'+name,t)for name,t in terms]
 assert [n for n,t in expected_terms]==i['expected_export_names']==pb['expected_exports']
 audit='let native_promise_protocol_expected = [\n'+''.join('  ('+json.dumps(n)+', '+json.dumps(t)+');\n'for n,t in expected_terms)+']\n';diffs=[]
 for cc,oc in zip(c['controls'],op['control_sources']):
  assert cc['kind']==oc['kind']and cc['unit']==oc['unit']and cc['template']==oc['source']
  before=ref(oc['source']).read_text();after=ref(cc['source']).read_text()
  if cc['kind']=='export-audit':
   assert cc['source']==oc['source']and sha(ref(cc['source']))=='44f0cd6d02e92370246c5ee2ff8ae998b488cc8fc5047af515a9e198fffb1375'
   assert after.count(audit)==1 and 'aconv (concl th) (parse_term expected_text)'in after and 'hyp th <> [] || frees (concl th) <> []'in after and 'List.length actual <> 3'in after and 'Native_core_audit.native_core_expected_axioms'in after
  else:
   assert after==before.replace(op['nonce'],o['nonce']).replace(op['request_directory'],o['request_directory']).replace(op['new_session_directory'],o['new_session_directory'])
   diffs.append(''.join(difflib.unified_diff(before.splitlines(True),after.splitlines(True),fromfile=oc['source']['path'],tofile=cc['source']['path'])))
 assert len(c['controls'])==3 and ref(i['controls_source_diff']).read_text()==''.join(diffs)
 for path,priorref,diffref,oldname,newname,hashkey in [(c['builder'],i['controls_builder_template'],i['controls_builder_diff'],'controls-build-proposal-v11.json','controls-build-proposal-v12.json','builder_sha256'),(p['runner'],i['proof_runner_template'],i['proof_runner_diff'],'proof-proposal-v11.json','proof-proposal-v12.json','runner_sha256')]:
  oldpath=ref(priorref);current=Path(path);before=oldpath.read_text();after=current.read_text();ast.parse(after)
  assert after==before.replace(oldname,newname)and sha(current)==(c if hashkey=='builder_sha256'else p)[hashkey]
  assert ref(diffref).read_text()==''.join(difflib.unified_diff(before.splitlines(True),after.splitlines(True),fromfile=str(oldpath),tofile=str(current)))
 prior=ref(i['proof_boundary_template']);current=Path(o['queue_boundary_verifier']);before=prior.read_text()
 expected=before.replace('after-promise-failure9-review-v1.py','after-promise-failure10-review-v1.py').replace('4ad89ffc91a117688fe27446f90f5301e5e044f9898be43b81a8dc37f491f821','f3b4673862048a1afd56a3b9f0f6cd3211afee09e25a500c330569d1b810cb1d').replace('00f2358ab1aa525e270348e5b7a3233510db420b462134afc2e9c0a54ec029ee','89aee896420aeeedd9aa0699a1152ae8821fa9fa0dc9fb339ec7504ecd4671a8').replace("len(p['complete_failed_request_chain'])==9","len(p['complete_failed_request_chain'])==10")
 assert current.read_text()==expected and sha(current)==o['queue_boundary_verifier_sha256'];ast.parse(expected)
 assert ref(i['proof_boundary_diff']).read_text()==''.join(difflib.unified_diff(before.splitlines(True),expected.splitlines(True),fromfile=str(prior),tofile=str(current)))
 bc=s['current_boundary'];assert bc['reviewer']['path']==c['active_preservation']['reviewer']==o['retained_parents_verifier']
 assert ref(bc['reviewer'])and bc['reviewer']['sha256']==c['active_preservation']['reviewer_sha256']==o['retained_parents_verifier_sha256']
 assert ref(bc['expected_report'])and bc['expected_report']['sha256']==c['active_preservation']['expected_report_sha256']=='89aee896420aeeedd9aa0699a1152ae8821fa9fa0dc9fb339ec7504ecd4671a8'
 assert sb['parent_identity']==cb['parent_identity']==pb['old_parent_identity']==bc['selected_parent_identity']and sb['parent_identity']['pid']==3731
 assert bc['selected_baseline_units']==429 and bc['native_live_count']==14 and bc['linux_terminal_historical_count']==48
 assert set(o)=={'request_directory','new_session_directory','nonce','load_objects','request_sha256','request_bytes','queue_boundary_verifier','queue_boundary_verifier_sha256','retained_parents_verifier','retained_parents_verifier_sha256'}
 objects=[str(Path(c['build_directory'])/'native_promise_protocol_admission.cmo'),str(Path(s['build_directory'])/'source_actual_promise_protocol.cmo'),str(Path(c['build_directory'])/'native_promise_protocol_export_audit.cmo'),str(Path(c['build_directory'])/'native_promise_protocol_server.cmo')]
 request='\t'.join(objects)+'\n';assert o['load_objects']==objects and o['request_bytes']==len(request.encode())==672 and o['request_sha256']==hashlib.sha256(request.encode()).hexdigest()
 stages=recipe['stages'];assert [x['name']for x in stages]==['source','controls','proof']
 for stage,raw,receipt in zip(stages,[str(Path(s['build_directory'])/'build-checkpoint.json'),str(Path(c['build_directory'])/'build-checkpoint.json'),str(Path(o['request_directory'])/'checkpoint.json')],[i['future_source_receipt'],i['future_controls_receipt'],i['future_proof_receipt']]):
  assert stage['raw_receipt']==raw and stage['receipt']==receipt
  assert Path(stage['receipt']).parent==Path(stage['wrapper']).parent==Path(stage['stdoutstderr']).parent==L
 expected_paths=[s['build_directory'],c['build_directory'],o['request_directory'],o['new_session_directory'],i['future_control_proposal'],i['future_proof_proposal']]
 for stage in stages:expected_paths += [stage['receipt'],stage['wrapper'],stage['stdoutstderr']]
 expected_paths += [recipe[k]for k in ['initial_review','source_artifact_review','controls_artifact_review','preproof_boundary','materialization_report','result']]
 expected_paths += [str(L/('hol-native-promise-protocol-proof-attempt12-'+name))for name in ['target.log','request.txt','child-identity.txt','export-ledger.json']]
 assert recipe['future_exclusive_paths']==expected_paths and len(expected_paths)==len(set(expected_paths))
 assert all(Path(f).is_absolute()and R in Path(f).parents for f in expected_paths)
 # Actual selected source CMI providers, using the same original compiler command.
 command=[a.replace(sb['build_directory'],s['build_directory'])for a in sb['new_sources'][0]['command']];dirs=[Path(command[n+1])for n,a in enumerate(command)if a=='-I'];selected=[];count=0
 for unit in ['Hol_fast','Con_leche','Source_table_records']:
  path=next(d/(unit.lower()+'.cmi')for d in dirs if(d/(unit.lower()+'.cmi')).exists());assert sha(path)==allpins[str(path)]
  text=subprocess.check_output([sb['ocamlobjinfo'],str(path)],text=True,timeout=15);imports={n:h for h,n in CRC.findall(text)}
  for n,h in imports.items():assert sb['expected_interface_crcs'][n]==h;count+=1
  selected.append(dict(unit=unit,path=str(path),sha256=sha(path),self_crc=imports[unit]))
 parent=None
 if live:
  t=Path(tempfile.mkdtemp(prefix='conleche-call-complete-recipe-review-'));out=t/'parents.json';r=subprocess.run([sys.executable,bc['reviewer']['path'],'--output',str(out)],capture_output=True,text=True,timeout=120)
  assert r.returncode==0,(r.stdout,r.stderr);assert sha(out)==bc['expected_report']['sha256'];parent=load(out)
  assert parent['native_count']==14 and len(parent['complete_failed_request_chain'])==10
 for f in recipe['future_exclusive_paths']:assert not Path(f).exists(),('already used',f)
 return dict(status='fixed_call_complete_recipe_static_review_passed_no_execution',pins=len(allpins),selected_interface_crc_comparisons=count,selected_providers=selected,all21_statements_and_other20_bodies_unchanged=True,only_direct_call_complete_witness_elimination_changed=True,exact_control_sources_and_auditor21_conclusions=True,guarded_helper_deltas_verified=True,source_limits=SL,controls_limits=CL,proof_limits=PL,one_source_three_controls_one_proof_no_retry=True,current14=parent,live_readback_skipped=not live)
def compile_receipt(path,wrapper,expected_status,commands,limits,expected_boundary):
 cp=load(path);w=load(wrapper);assert w['helper_exit_code']==0 and w['helper_reaped']and w['raw_checkpoint_sha256']==w['durable_checkpoint_sha256']==sha(path)
 assert sha(w['raw_checkpoint'])==sha(path)and sha(w['stdoutstderr'])==w['stdoutstderr_sha256']
 assert cp['status']==expected_status and cp['kernel_or_session_not_executed']and cp['native_live_retained']==14
 key='failed_boundary_readback'if len(commands)==1 else 'preservation_readback'
 assert sha(cp[key])==cp[key+'_sha256']==expected_boundary
 for f,h in cp['artifacts'].items():assert sha(f)==h
 assert len(cp['commands'])==len(cp['new_source_outputs'])==len(commands)
 for actual,cmd in zip(cp['commands'],commands):
  assert actual['command']==cmd and actual['passed']and actual['exit_code']==0 and actual['remaining_group']==actual['cleanup']==[]and actual['guard_stop']is None and actual['exception']is None
  assert actual['prelaunch_free_floor_kib']==limits['prelaunch_free_kib']and actual['deadline_seconds']==30 and actual['group_rss_cap_kib']==1048576 and actual['minimum_free_kib']>=2097152 and actual['minimum_free_percent']>=20
  assert sha(actual['log'])==actual['log_sha256']
 return cp
def objects_validate(base,outputs,expected,forbidden):
 spec=importlib.util.spec_from_file_location('reader',base['object_reader']);reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader);count=0;details=[]
 expected=dict(expected);expected.update({v['unit']:v['self_crc']for v in outputs})
 for v in outputs:
  assert re.fullmatch('[0-9a-f]{32}',v['self_crc'])
  for k in ['source','cmo','cmi']:assert sha(v[k])==v[k+'_sha256']
  assert Path(v['compiled_source']).read_bytes()==Path(v['source']).read_bytes()
  raw=Path(v['cmo']).read_bytes();desc=reader.unit(reader.Decoder(raw[int.from_bytes(raw[12:16],'big'):]).decode());assert desc==v['descriptor']and desc['name']==v['unit']and desc['provided_compunits']==[v['unit']]and not desc['force_link']
  assert not set(desc['required_initializers']+desc['relocation_get_compunits'])&forbidden
  for kind in ['cmo','cmi']:
   p=Path(v[kind]);text=subprocess.check_output([base['ocamlobjinfo'],str(p)],text=True,timeout=15);assert text==Path(str(p)+'.objinfo.txt').read_text();imports={n:h for h,n in CRC.findall(text)}
   assert imports[v['unit']]==v['self_crc']and not set(imports)&forbidden
   if kind=='cmo':assert imports==v['imports']
   for n,h in imports.items():assert expected[n]==h,(v['unit'],n,h);count+=1
  details.append(dict(unit=v['unit'],cmo_sha256=v['cmo_sha256'],cmi_sha256=v['cmi_sha256'],self_crc=v['self_crc'],descriptor=desc))
 return count,details
def source_actual(recipe,path,wrapper):
 i,s,c,p=inputs(recipe);b=load(ref(s['base_proposal']));commands=[[a.replace(b['build_directory'],s['build_directory'])for a in b['new_sources'][0]['command']]]
 cp=compile_receipt(path,wrapper,'native_promise_protocol_source_built_not_executed',commands,SL,s['current_boundary']['expected_report']['sha256']);v=cp['new_source_outputs'][0]
 assert dict(path=v['source'],sha256=v['source_sha256'])==s['source']and v['unit']=='Source_actual_promise_protocol'
 assert v['cmo']==p['overrides']['load_objects'][1]and Path(v['compiled_source'])==Path(s['build_directory'])/'source_actual_promise_protocol.ml'
 forbidden=set(b['forbidden_required_initialized_globals']);count,details=objects_validate(b,[v],b['expected_interface_crcs'],forbidden)
 required=v['descriptor']['required_initializers'];assert required==v['descriptor']['relocation_get_compunits']==['Hol_fast','Stdlib','Stdlib__List','Stdlib__Printf']and set(required)<=set(b['new_sources'][0]['available_globals'])
 selected=controls_admission(recipe,path)
 return dict(status='measured_source_abi_and_actual_exits_passed_no_initializer',receipt_sha256=sha(path),crc_comparisons=count,objects=details,source_limits=SL,actual_controls_provider_admission=selected)
def controls_admission(recipe,sourcepath):
 i,s,c,p=inputs(recipe);b=load(ref(c['base_proposal']));cp=load(sourcepath);src=cp['new_source_outputs'][0];oldsrc=load(b['actual_fresh_source_build'])['new_source_outputs'][0]
 commands=[[a.replace(b['build_directory'],c['build_directory']).replace(str(Path(oldsrc['cmo']).parent),str(Path(src['cmo']).parent))for a in item['command']]for item in b['new_sources']]
 expected=dict(b['expected_interface_crcs']);expected[src['unit']]=src['self_crc'];known=pins(c,b)
 for f,h in cp['artifacts'].items():
  if f in known:assert known[f]==h
  known[f]=h
 selected=[];count=0
 for command in commands:
  dirs=[Path(command[n+1])for n,a in enumerate(command)if a=='-I']
  for unit in ['Hol_fast','Con_leche','Source_table_records','Native_core_audit','Native_foundation_export_audit','Source_actual_promise_protocol','Unix','Dynlink']:
   path=next(d/(unit.lower()+'.cmi')for d in dirs if(d/(unit.lower()+'.cmi')).exists());assert sha(path)==known[str(path)]
   if unit==src['unit']:assert str(path)==src['cmi']
   text=subprocess.check_output([b['ocamlobjinfo'],str(path)],text=True,timeout=15);imports={n:h for h,n in CRC.findall(text)}
   for n,h in imports.items():assert expected[n]==h;count+=1
   entry=dict(unit=unit,path=str(path),sha256=sha(path),self_crc=imports[unit])
   if entry not in selected:selected.append(entry)
 return dict(first_found_providers=selected,crc_comparisons=count,compile_commands=commands,actual_source_cmi_selected=True)
def controls_actual(recipe,sourcepath,path,wrapper):
 i,s,c,p=inputs(recipe);b=load(ref(c['base_proposal']));src=load(sourcepath)['new_source_outputs'][0];oldsrc=load(b['actual_fresh_source_build'])['new_source_outputs'][0]
 commands=[[a.replace(b['build_directory'],c['build_directory']).replace(str(Path(oldsrc['cmo']).parent),str(Path(src['cmo']).parent))for a in item['command']]for item in b['new_sources']]
 cp=compile_receipt(path,wrapper,'native_promise_protocol_controls_built_not_executed',commands,CL,c['active_preservation']['expected_report_sha256'])
 for v,ctrl in zip(cp['new_source_outputs'],c['controls']):assert v['unit']==ctrl['unit']and dict(path=v['source'],sha256=v['source_sha256'])==ctrl['source']
 expected=dict(b['expected_interface_crcs']);expected[src['unit']]=src['self_crc'];forbidden=set(b['forbidden_required_initialized_globals']);count,details=objects_validate(b,cp['new_source_outputs'],expected,forbidden)
 audit=cp['new_source_outputs'][1];assert audit['unit']=='Native_promise_protocol_export_audit'and audit['imports'][src['unit']]==src['self_crc']
 # Authenticate required globals in the literal forthcoming four-object order.
 pb=load(ref(p['base_proposal']));assert sha(pb['old_checkpoint'])==pb['old_checkpoint_sha256'];old=load(pb['old_checkpoint']);assert len(old['new_baseline_units'])==429
 assert forbidden==set(pb['uninitialized_globals_excluded_from_load_requirements'])and len(forbidden)==12
 available=set(old['new_baseline_units'])-forbidden
 ordered=[cp['new_source_outputs'][0],src,cp['new_source_outputs'][1],cp['new_source_outputs'][2]]
 assert [v['cmo']for v in ordered]==p['overrides']['load_objects']
 for v in ordered:
  required=set(v['descriptor']['required_initializers']+v['descriptor']['relocation_get_compunits'])
  if v['unit']=='Source_actual_promise_protocol':required|={'Con_leche','Source_table_records'}
  assert v['unit']not in available and required<=available and not required&forbidden,(v['unit'],required-available)
  available.add(v['unit'])
 assert sorted(available|forbidden)==pb['expected_baseline_units']and len(pb['expected_baseline_units'])==433
 assert len(pb['new_parent_uninitialized_globals_for_future_admission'])==13
 return dict(status='measured_controls_abi_and_ordered_globals_passed_no_proof',receipt_sha256=sha(path),crc_comparisons=count,objects=details,ordered_objects=4,baseline429_to433_checked=True,source_self_crc=src['self_crc'],exact_auditor21_conclusions_unchanged=True,controls_limits=CL,proof_limits=PL)
def derivative(template,actual,allowed,added_pins):
 assert set(actual)==set(template)
 for k in set(template)-set(allowed):assert actual[k]==template[k],k
 for f,h in template['additional_pins'].items():assert actual['additional_pins'][f]==h
 expected=dict(template['additional_pins'])
 for f,h in added_pins.items():
  if f in expected:assert expected[f]==h
  expected[f]=h
 assert actual['additional_pins']==expected
 for f,h in expected.items():assert sha(f)==h
 return True
