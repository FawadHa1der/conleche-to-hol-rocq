"""Finite repository-only G04 inventory. Never opens a tool, build or object path."""
import hashlib,json,re
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';L=R/'verification/logs'
O=C/'evidence/hol-dynamic-stage2-linux-source-design-v1';READS={}
def require(ok,msg):
 if not ok:raise ValueError(msg)
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p,expected=None):
 require(p.is_relative_to(R)and p.resolve()==p,'repository-only exact retained path')
 require(p.suffix in ('.json','.py','.ml','.md'), 'source/metadata extension only')
 def ident():
  s=p.stat();return[s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns]
 before=ident();b=p.read_bytes();require(before==ident()and before[3]==1,'snapshot identity')
 row=dict(sha256=sha(b),bytes=len(b),identity=before)
 require(expected is None or row['sha256']==expected,'pin mismatch '+str(p))
 require(str(p)not in READS or READS[str(p)]==row,'changed retained input')
 READS[str(p)]=row;return b
def obj(p,expected=None):return json.loads(read(p,expected))
def retained(old):
 if Path(old).is_absolute():
  require('/port/'in old,'only historical repository source remap')
  suffix=old.split('/port/',1)[1]
 else:suffix=old
 p=R/suffix
 require('..'not in Path(suffix).parts,'noncanonical historical path');return p
def unit(stem):return stem[0].upper()+stem[1:]
def mask(s):
 out=list(s);i=0;depth=0;quote=None
 while i<len(s):
  if depth:
   if s.startswith('(*',i):depth+=1;out[i:i+2]='  ';i+=2
   elif s.startswith('*)',i):depth-=1;out[i:i+2]='  ';i+=2
   else:
    if s[i]!='\n':out[i]=' '
    i+=1
  elif quote:
   if quote=='"'and s[i]=='\\':out[i:i+2]='  ';i+=2
   else:
    if s[i]==quote:quote=None
    if s[i]!='\n':out[i]=' '
    i+=1
  elif s.startswith('(*',i):depth=1;out[i:i+2]='  ';i+=2
  elif s[i]in ('"','`'):quote=s[i];out[i]=' ';i+=1
  else:i+=1
 require(not depth and quote is None,'unclosed ML lexical form');return ''.join(out)
def facts(b):
 s=b.decode();clean=mask(s)
 return dict(source_open_order=re.findall(r'(?m)^\s*open\s+([A-Z][A-Za-z_0-9]*)\s*;;',clean),
  qualified_module_references=sorted(set(re.findall(r'\b([A-Z][A-Za-z_0-9]*)\.',clean))),
  forbidden_calls=sorted(set(re.findall(r'\b(?:new_axiom|mk_thm|Obj\.magic|Obj\.set_field)\b',clean))))
def write(p,j):
 with p.open('x')as f:json.dump(j,f,indent=2,sort_keys=True);f.write('\n')
def main():
 read(Path(__file__).resolve())
 ledger=obj(C/'whole-goal-gap-priority-ledger-v1.json','3d80c859a71ed63d136048a38b08d0c8a6753dfcec141f0673cf8f0c12b17e12')
 read(C/'WHOLE_GOAL_GAP_PRIORITY_LEDGER_V1.md');read(C/'CONTINUE.md');read(R/'verification/CLOUD_HANDOFF.json')
 proof=obj(L/'hol-native-dynamic-restore-stage2-proof-proposal-v4.json','4083a1029d9499e4e46bda5f5ed447a6971f05cd78b0f54ed89c8da4dc736080')
 build=obj(L/'hol-native-dynamic-restore-stage2-build-proposal-v8.json','d1fb1967e6d19749c74738793dea77b1c4ad35df0c1e6a64f0ec23ac04086497')
 stage3=obj(L/'hol-native-dynamic-restore-stage3-restoration-plan-v1.json','8c878e88f9215a5817c930673a861a21d22c02d10fbb64083ef5378f9b6136ae')
 knot=obj(L/'hol-native-dynamic-knot-restoration-plan-v1.json','aee92daa2b854e9c0c8f1218bd8cf7ea224ab9422ffe10e081ee3a03b3cdcdf5')
 hundred=obj(C/'remaining100-contract-v1.json','87d4a7cbf637a23906d736ba707cf55305c0e8618833dd1b57b63eec0f8c1abf')
 hundredplan=obj(C/'remaining100-linux-plan-v3.json')
 toolchain=obj(C/'hol-remaining100-toolchain-provenance-v1.json')
 frame=obj(C/'hol-remaining100-toolchain-frame-v1.json')
 signature=obj(L/'hol-native-dynamic-restore-stage2-signature-closure-recovery-v6.json')
 coverage=obj(L/'hol-native-dynamic-restore-stage2-signature-closure-coverage-v6.json')
 project=obj(C/'hol-project-reconstruction-manifest-v1.json','c56e1db0932ab95f0dc6f937d3f2a1284c9c5a53c7b3b6164b60c16917028ff0')
 support=obj(C/'hol-compile-support-manifest-v2.json')
 accepted242=obj(C/'evidence/hol-remaining100-toolchain-membership-diagnosis-v1/selected-static32-result.json',
  'd8095cd7a238210092cd36dafdfa244d41bbceda491d1bbf38384f993ca9f389')
 project_sources={x['unit']:x for x in project['sources']}
 history_names=[
  'hol-native-dynamic-restore-stage2-proof-root-launch-review-v4.json',
  'hol-native-dynamic-restore-stage2-proof-ready-independent-review-v4.json',
  'hol-native-dynamic-restore-stage2-proof-ready-preparation-validation-v4.json',
  'hol-native-dynamic-restore-stage2-proof-ready-materialization-v4.json',
  'hol-native-dynamic-restore-stage2-compiled-review-v1.json',
  'hol-native-dynamic-restore-stage2-compiled-root-review-v1.json',
  'hol-native-dynamic-restore-stage2-proof-controls-compiled-review-v1.json',
  'hol-native-dynamic-restore-stage2-proof-controls-compiled-root-review-v1.json',
  'hol-native-dynamic-restore-stage2-build-visibility-correction-v2.json',
  'hol-native-dynamic-restore-stage2-interface-recovery-root-review-v3.json',
  'hol-native-dynamic-restore-stage2-build-cohort-signature-correction-v5.json',
  'hol-native-dynamic-restore-stage2-cohort-signature-survey-root-review-v5.json',
  'hol-native-dynamic-restore-stage2-declared-interface-correction-v6.json',
  'hol-native-dynamic-restore-stage2-declared-interface-root-review-v6.json',
  'hol-native-dynamic-restore-stage2-auditor-parser-correction-v8.json',
  'hol-native-dynamic-restore-stage2-build-root-launch-review-v8.json',
  'hol-native-dynamic-restore-stage2-proof-v4-parser-regression.json',
  'hol-native-dynamic-restore-stage2-proof-parent-lineage-v1.json',
  'hol-native-dynamic-restore-stage3-cohort-signature-recovery-preparation-v1.json',
  'hol-native-dynamic-restore-stage2-proof-root-memory-observations/sample001.json',
  'hol-native-dynamic-restore-stage2-proof-root-memory-observations/sample002.json',
  'hol-native-dynamic-restore-stage2-proof-root-memory-observations/sample002-runner-deferral.json']
 history={n:obj(L/n)for n in history_names}
 for name in ['hol-native-dynamic-restore-stage2-proof-v4.py','hol-native-dynamic-restore-stage2-build-v8.py',
   'hol-native-dynamic-restore-stage2-proof-v4-parser-regression.py','hol-native-cmo-metadata-reader-v1.py']:
  read(L/name)
 # Authenticate all selected retained-repository references available in the proposal.
 for key in ['runner','control_build_helper']:
  ref=proof[key]
  if isinstance(ref,str):read(retained(ref),proof[key+'_sha256'])
  else:read(retained(ref['path']),ref['sha256'])
 rows=proof['pending_prerequisite_outputs']+proof['pending_controls'];byunit={x['unit']:x for x in rows}
 require(len(byunit)==len(rows)==len(proof['load_units'])==35,'35 unique loads')
 sources={};loads=[]
 for i,n in enumerate(proof['load_units']):
  r=byunit[n];p=retained(r['source']);b=read(p,r['source_sha256']);sources[n]=b
  loads.append(dict(order=i+1,unit=n,source=str(p.relative_to(R)),sha256=sha(b),bytes=len(b),
   role='mathematical_source'if p.parent==R/'hol-light'else 'historical_control_requires_Linux_review',
   historical_cmo=r.get('cmo'),historical_cmi=r.get('cmi'),historical_self_crc=r.get('self_crc'),
   historical_objects_reusable=False,actual_Linux_cmo_sha256=None,actual_Linux_cmi_sha256=None))
 targets=[x['unit']for x in loads if x['role']=='mathematical_source'];require(len(targets)==31,'31 mathematical sources')
 for x in proof['exact_export_quotations']+proof['exact_declaration_quotations']:
  require(x['quotation']in sources[x['unit']].decode(),'original quotation absent from exact source '+x['name'])
  if 'quotation_sha256'in x:require(sha(x['quotation'].encode())==x['quotation_sha256'],'quotation pin')
 require(len(proof['expected_exports'])==len(proof['exact_export_quotations'])==146,'exports')
 require(len(proof['exact_declaration_quotations'])==37 and len(proof['expected_registration_witnesses'])==46,'declarations/witnesses')
 prior=[]
 for x in hundred['prior_link_command']:
  if isinstance(x,str)and x.endswith('.cmo'):
   p=R/'hol-light'/(Path(x).stem+'.ml')
   if p.is_file():prior.append(unit(Path(x).stem))
 require(len(prior)==len(set(prior))==242,'exact candidate base source membership')
 next100=[x['unit']for x in hundred['sources']]
 require(len(next100)==len(set(next100))==100 and not(set(next100)&set(prior)),'100 source extension')
 baseline=prior+next100;require(not(set(baseline)&set(targets)),'stage2 excluded from100')
 math={}
 for n in baseline+targets:
  require(n in project_sources,'source reconstruction authority '+n)
  p=R/project_sources[n]['source']
  old='/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/'+str(p.relative_to(R))
  require(p.parent==R/'hol-light','source reconstruction repository scope '+n)
  expected=project_sources[n]['sha256']
  if old in proof['pinned_files']:require(proof['pinned_files'][old]==expected,'overlapping historical source pin')
  if n in prior:require(accepted242['inputs'].get(str(p))==expected,'accepted242 retained source identity '+n)
  b=read(p,expected);f=facts(b)
  math[n]=dict(source=str(p.relative_to(R)),sha256=sha(b),bytes=len(b),**f,
   source_membership='accepted242_recipe'if n in prior else 'conditional_HOL100_recipe'if n in next100 else 'stage2_target',
   actual_Linux_provider_authentication=False)
 require(set(math)==set(project_sources),'complete existing373 source reconstruction')
 for r in hundred['sources']:require(math[r['unit']]['sha256']==r['source_sha256'],'HOL100 source pin')
 historical_math=[n for n in build['accepted_baseline']['unit_names']if n in math]
 require(set(historical_math)==set(baseline)and len(historical_math)==342,'446 registry project source equality')
 records={x['unit']:x for x in build['source_cohort']['records']};commands={x['unit']:x['command']for x in build['new_sources']}
 edges=[];seen=set(baseline);external=set();prior_needed=set()
 for n in targets:
  r=records[n];cmd=commands[n];opens=[cmd[i+1]for i,t in enumerate(cmd[:-1])if t=='-open']
  require(math[n]['source_open_order']==r['dependency_edges']['current_source_open_order'],'literal open order '+n)
  dependencies=set(r['dependencies'])|set(math[n]['source_open_order'])|set(opens)|set(math[n]['qualified_module_references'])
  # Namespace prefixes List/Printf are external OCaml modules; do not invent project providers.
  project=sorted(dependencies&set(math));providers=sorted(dependencies-set(math))
  require(set(project)<=seen,'stage2 project prerequisite order '+n)
  prior_needed.update(set(project)&set(baseline));external.update(providers)
  edges.append(dict(unit=n,source_open_order=math[n]['source_open_order'],historical_ordered_command_opens=opens,
   historical_dependency_edges=r['dependency_edges'],project_dependencies=project,external_provider_names=providers,
   final_fresh_CMO_global_and_CMI_import_closure='unobserved_requires_strict_postcompile_audit'))
  seen.add(n)
 # Source-open ancestors are explicitly a source relation, not a compiled-CRC claim.
 ancestor=set(targets);pending=list(targets)
 while pending:
  n=pending.pop();f=math[n];deps=set(f['source_open_order'])|set(f['qualified_module_references'])
  if n in records:deps.update(records[n]['dependencies'])
  for d in deps&set(math):
   if d not in ancestor:ancestor.add(d);pending.append(d)
 signature_sources=[]
 for x in signature['recovery']['files']:
  p=retained(x['current_source']);b=read(p,x['current_source_sha256'])
  signature_sources.append(dict(unit=x['unit'],source=str(p.relative_to(R)),sha256=sha(b),
   historical_expected_cmi_sha256=x['expected_original_sha256'],historical_expected_crc=x['historical_expected_self_crc'],
   historical_observed_importers=x['observed_importers'],signature_only=True,
   Linux_reuse_allowed=False,fresh_Linux_need_unobserved=True))
 future32=[]
 for x in stage3['ordered_sources']:
  p=retained(x['source']['path']);b=read(p,x['source']['sha256'])
  require(len(b)==x['source']['bytes'],'stage3 exact source size')
  future32.append(dict(unit=x['unit'],source=str(p.relative_to(R)),sha256=sha(b),bytes=len(b)))
 require(len(future32)==32 and not({x['unit']for x in future32}&set(next100)),'stage3 source set')
 selected13=knot['closure']['target_topological_order'];allunits={x['unit']:x for x in knot['ordered_units']}
 future13=[]
 for n in selected13:
  x=allunits[n];p=retained(x['host_source']);b=read(p,x['host_source_sha256'])
  future13.append(dict(unit=n,source=str(p.relative_to(R)),sha256=sha(b),bytes=len(b)))
 audit_contract=dict(exact_load_order=proof['load_units'],exact_export_quotations=proof['exact_export_quotations'],
  exact_declaration_quotations=proof['exact_declaration_quotations'],registration_witnesses=proof['expected_registration_witnesses'],
  expected_new_types=proof['expected_new_types'],runtime_acceptance=proof['runtime_acceptance'],
  protocol_labels=proof['corrected_runner_source']['protocol_labels'],
  historical_prestate_only=proof['expected_prestate'],Linux_prestate_counts=None,Linux_prestate_terms_receipt=None,
  actual_Linux_definition_delta=None,actual_Linux_constant_delta=None,
  old_registry446_and_prospective481_not_Linux_counts=True)
 inventory=dict(schema='hol_dynamic_stage2_linux_retained_source_inventory_v1',loads=loads,
  mathematical_source_count=31,historical_control_count=4,source_bytes_35=sum(len(b)for b in sources.values()),
  export_count=146,declaration_pairs=37,registration_witnesses=46,new_types=3,
  exact_original_quotations_present_in_hash_identical_sources=True,
  accepted_Linux_mathematical_prefix=242,conditional_HOL100_mathematical_prefix=342,
  HOL100_acceptance_anchor=None,HOL100_definition_delta=None,HOL100_runtime_registry_anchor=None,
  project_source_baseline=baseline,base242=prior,conditional100=next100,
  all373_source_facts=math,stage2_dependency_records=edges,
  direct_prior_project_requirements=sorted(prior_needed),conservative_source_ancestors=sorted(ancestor),
  external_provider_names=sorted(external),historical446_math_names_equal_conditional342=True,
  stage2_HOL100_intersection=[],stage3_HOL100_intersection=[],
  historical_signature_only32=signature_sources,historical_declared27=build['declared_interfaces'],
  historical_selected682_count=len(build['selected_interfaces']),historical_unknown_self_CRC_units=[x['unit']for x in build['selected_interfaces']if x.get('expected_crc')is None],
  historical_signature_edge_count=coverage['numeric_import_edges'],
  historical_signature_import_unit_count=coverage['numeric_import_units'],
  historical_signature_metadata_is_not_Linux_compatibility=True,
  existing_project_reconstruction_count=len(project_sources),
  historical_compile_support_count=support['compile_support_source_count'],
  historical_compile_namespace_boundary=support['boundary'],
  accepted242_retained_source_pins_all_match=True,
  stage3_sources=future32,stage3_original_missing_interfaces=stage3['interface_plan']['missing_cohort_original_interfaces'],
  stage3_exports=129,stage3_declarations=19,stage3_controls_unimplemented=True,
  later13_targets=future13,later13_exports=77,later_historical_additional_closure=1417,
  tool_versions=toolchain['recorded_required_versions'],historical_selected_Linux_tool_identities=hundred['selected_executable_identities'],
  proposed_Linux_resource_template=hundredplan['resource_policy'],
  historical_Mac_proof_limits=proof['limits'],historical_Mac_compile_limits=build['limits'],
  historical_failures={k:build[k]for k in ['failed_v2_attempt','failed_v4_attempt','failed_v7_attempt']},
  historical_admission_refusal=history[history_names[-1]],
  actual_Linux_sources_compiled=False,actual_provider_or_artifact_reads=False,actual_process_or_lock_or_archive=False,
  implementation_authorized=False,launch_authorized=False,proof_acceptance=False,full_port_complete=False)
 for p,x in list(READS.items()):read(Path(p),x['sha256'])
 O.mkdir(exist_ok=False);write(O/'inventory.json',inventory);write(O/'exact-audit-contract.json',audit_contract)
 write(O/'input-pins.json',READS)
 print(json.dumps(dict(inputs=len(READS),sources373=len(math),target31=len(targets),source_ancestor_count=len(ancestor),
  direct_prior_requirements=len(prior_needed),external_provider_names=sorted(external),signature_only32=len(signature_sources),
  stage3_sources=len(future32),later13=len(future13),inventory_sha256=sha((O/'inventory.json').read_bytes()))))
if __name__=='__main__':main()
