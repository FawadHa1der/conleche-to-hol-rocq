"""Metadata-only: preserve twelve local attempts and eight exact pairs; prepare Main4440 audit."""
from pathlib import Path
import json,hashlib,re,difflib,ast,copy
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native';S='rocq-parallel-worker-claim-machine'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def save(p,x):
 assert not p.exists(),p;p.write_text(json.dumps(x,indent=2)+'\n'if isinstance(x,dict)else x)
OP=L/'rocq-parallel-selected-record-call-native-audit-proposal-v1.json';OH=L/'rocq-parallel-selected-record-call-native-kernel-v1.py';op=load(OP)
assert sha(OP)=='d501884be537b3122cf854f21e9bb44d7d76047558428313d88a7f8332ebf44c';assert sha(OH)=='1491000d4dff398307e738b30ea1bb686224a7efa7da32b75b9b6ed5fdf50ed0'
C=L/'rocq-parallel-selected-record-call-closure-checkpoint.json';c=load(C);assert sha(C)=='3a4fc36e6d7d9c6ca8f08adf9a8fc95060df5040152059c6b39628d75b5738f0'and c['module_count']==4432
Original=L/(S+'-source-proposal-v5.json');base=load(Original);assert sha(Original)=='ab277d6290b48817df7decad0d20b7c9e934dd1ea7e61163ce281d006c13c992'
Q=L/(S+'-continuation-proposal-v4.json');q=load(Q);CH=L/(S+'-continuation-v4.py');ann=q['approved_definition_annotation']
scope={'re':re}
for node in ast.parse(CH.read_text()).body:
 if isinstance(node,ast.FunctionDef)and node.name in['mask','skeleton']:exec(compile(ast.Module(body=[node],type_ignores=[]),'<proof-mask-only>','exec'),scope)
mods=base['new_source_order'];sources=copy.deepcopy(base['sources']);objects={};records={};attempts=[];snapshot=N/'main4440-successful-firstcheck-pairs';assert not snapshot.exists();snapshot.mkdir()
for num in range(1,13):
 receipt=L/(S+f'-firstcheck-attempt{num}-checkpoint.json');f=load(receipt);log=L/(S+f'-firstcheck-attempt{num}.log');std=L/(S+f'-firstcheck-attempt{num}-stdoutstderr.log');text=log.read_text()
 assert f['helper_exit_code']==(0 if num==12 else 1)and f['helper_exited_and_reaped']and sha(log)==f['log_sha256']
 assert 'RESOURCE STOP'not in text and 'MONITOR ERROR'not in text
 rows=re.findall(r'^BUILD (\w+)\n(?:(?!^BUILD ).)*?^EXIT (-?\d+) seconds ([0-9.]+) peakKiB (\d+) native_min_free_percentage (\d+)$',text,re.M|re.S)
 assert[n for n,code,*_ in rows if code=='0']==f['passed_modules']
 for name,code,seconds,peak,pressure in rows:
  if code!='0':continue
  assert name not in objects
  pair={'source_sha256':f['outputs'][name]['.v'],'object_sha256':f['outputs'][name]['.vo']};objects[name]=pair
  source=R/'rocq'/(name+'.v');archive=L/(S+f'-attempt{num}-'+name+'.v');assert sha(source)==sha(archive)==pair['source_sha256']
  sources[name].update(sha256=sha(source),source_text=source.read_text(),immutable_archive=str(archive),archive_sha256=sha(archive))
  for ext,key in[('.v','source_sha256'),('.vo','object_sha256')]:
   z=N/'build'/(name+ext);assert sha(z)==pair[key];(snapshot/z.name).write_bytes(z.read_bytes())
  records[name]={'receipt':str(receipt),'receipt_sha256':sha(receipt),'log':str(log),'log_sha256':sha(log),'stdoutstderr':str(std),'stdoutstderr_sha256':sha(std),'first_pass_attempt':num,'overall_helper_exit_code':f['helper_exit_code'],'module_compiler_exit_code':0,'module_seconds':float(seconds),'module_peak_rss_kib':int(peak),'module_minimum_memory_free_percentage':int(pressure)}
 for name in mods:
  archive=L/(S+f'-attempt{num}-'+name+'.v');assert archive.exists()
  if num>1:assert f['source_snapshots'][str(archive)]==sha(archive)
 attempts.append({'attempt':num,'receipt':str(receipt),'receipt_sha256':sha(receipt),'log_sha256':sha(log),'stdoutstderr_sha256':sha(std),'helper_exit_code':f['helper_exit_code'],'helper_exited_and_reaped':True,'passed_modules':f['passed_modules'],'compiler_results':[dict(module=name,exit_code=int(code),seconds=float(seconds),peak_kib=int(peak),minimum_pressure_percentage=int(pressure))for name,code,seconds,peak,pressure in rows]})
assert list(objects)==mods and len(objects)==8
for suffix in['.log','-checkpoint.json','-stdoutstderr.log']:assert not(L/(S+'-firstcheck-attempt13'+suffix)).exists()
normalized=copy.deepcopy(base['sources']);normalized[ann['module']]['source_text']=normalized[ann['module']]['source_text'].replace(ann['old'],ann['new']);changed={}
for name in mods:
 before=normalized[name]['source_text'];after=sources[name]['source_text'];count=len(sources[name]['planned_theorems']);assert scope['skeleton'](before,count)==scope['skeleton'](after,count)
 a=list(re.finditer(r'\bProof\.(.*?)\bQed\.',scope['mask'](before),re.S));b=list(re.finditer(r'\bProof\.(.*?)\bQed\.',scope['mask'](after),re.S));changed[name]=[i+1 for i,(x,y)in enumerate(zip(a,b))if x[1]!=y[1]]
remaining=['All eight complete modules passed local firstchecks; separate independent kernel acceptance is pending.']+base['explicit_remaining_boundaries'][1:-1]+['Final full recursive audit and full-port completion remain required after any scoped independent audit.']
SP=L/(S+'-final-source-binding-v1.json');sp={'status':'eight_local_firstchecks_passed_independent_kernel_pending','new_source_order':mods,'sources':sources,'original_binding':str(Original),'original_binding_sha256':sha(Original),'saved_prior_checkpoint':str(C),'saved_prior_checkpoint_sha256':sha(C),'accepted_direct_provider_tables':base['accepted_direct_provider_tables'],'new_source_dependencies':base['fresh_dependency_order'],'literal_upstream_excerpts':base['literal_upstream_excerpts'],'source_binding':base['source_binding'],'explicit_remaining_boundaries':remaining,'approved_single_definition_annotation':ann,'changed_proof_body_numbers':changed,'proof_body_count':85,'historical_status_note':'Original v1/v3/v4/v5 source packets say uncompiled; this is historical. All eight current modules passed local firstchecks across attempts1,3,4,6,12. Independent kernel acceptance remains pending.','exact_corrections':['Machine: reduced nth_error equality reflexivity and uniform main_actor_absent put_other proof.','Allocation: explicit structural seq cons equality before IH.','RecordAvailability: explicit convertible option_map and exact Silent event parameters.','CounterAvailability: root-approved busy table/actor type annotation only; proof repairs instantiate advances and unused runtime arguments, convert Size alias, separate closing tactic token, and reduce inside pair arithmetic.','QueuePrimitives, CursorPrimitives, Observation and CursorAlignment are byte-identical to original frozen v5.'],'continuation_proposal':str(Q),'continuation_proposal_sha256':sha(Q),'continuation_helper':str(CH),'continuation_helper_sha256':sha(CH)};save(SP,sp)
DF=L/(S+'-final-source-diff-v1.diff');PF=L/(S+'-final-proof-only-diff-v1.diff')
for path,binding,label in[(DF,base['sources'],'original-v5'),(PF,normalized,'v5-plus-approved-busy-annotation')]:save(path,''.join(''.join(difflib.unified_diff(binding[name]['source_text'].splitlines(True),sources[name]['source_text'].splitlines(True),fromfile=label+'/'+name+'.v',tofile='local-pass/'+name+'.v'))for name in mods))
Summary=L/(S+'-local-firstcheck-summary-v1.json');save(Summary,{'status':'all_eight_local_firstchecks_passed_independent_kernel_pending','new_objects':objects,'firstcheck_records':records,'all_twelve_attempts':attempts,'no_passed_pair_rebuilt':True,'no_resource_or_monitor_stop':True,'original_definitions_statements_imports_preserved_except_single_approved_annotation':True,'approved_annotation':ann,'changed_proof_body_numbers':changed,'all_failed_sources_and_outputs_preserved':True,'attempt13_not_run_stopped_at_success':True,'guards_unchanged':True,'historical_status_note':sp['historical_status_note'],'full_port_complete':False})
P=L/(S+'-native-audit-proposal-v1.json');H=L/(S+'-native-kernel-v1.py')
helper=OH.read_text().replace(str(OP),str(P)).replace('4432','4440').replace('4430','4432').replace("['SourcePromiseRecordReplyShape', 'SourcePromiseSelectedRecordCall']",repr(mods)).replace('both2','all8').replace('pairs+2','pairs+8');ast.parse(helper);save(H,helper)
p={k:op[k]for k in['native_provenance','native_provenance_sha256','native_checker','python_executable','native_environment','inherited_relevant_variables_expected','guards','actual_free_kib_admission_floor','fully_recursive_audited_module_count','final_recursive_audit_required','full_port_complete','registration_mutation','compiler_or_kernel_launched']}
p.update(status='prepared4440_eight_target_kernel_audit_not_run',prior_checkpoint=str(C.relative_to(R)),prior_checkpoint_sha256=sha(C),prior_module_count=4432,module_count=4440,new_modules=mods,new_objects=objects,successful_source_object_snapshot=str(snapshot),firstcheck_records=records,firstcheck_evidence_kind='Eight individual modules passed across attempts1,3,4,6,12; early overall helpers exited1 only after preserving prior module passes. Attempt12 exited0; no passed module rebuilt. All twelve source/log/receipt versions retained.',source_plan=str(SP.relative_to(R)),source_plan_sha256=sha(SP),helper=str(H),helper_sha256=sha(H),predecessor_helper=str(OH),predecessor_helper_sha256=sha(OH),predecessor_proposal=str(OP),predecessor_proposal_sha256=sha(OP),scope='One selected-PC combined runtime from abstract initialized spawn through real record calls, stop.get, deferred pop, cursor claim/consume and dependency-count calls. Derives actor freshness/origin/ledger order, physical count mirrors, phase-sensitive cursor alignment, and per-PC record/counter availability. Actual selected wait/install/result/Main transitions, native identities, fairness/termination and final recursive audit remain open.',explicit_remaining_boundaries=remaining,historical_status_note=sp['historical_status_note'],metadata_generator=str(Path(__file__).resolve()),metadata_generator_sha256=sha(__file__),final_source_diff=str(DF),final_source_diff_sha256=sha(DF),proof_only_diff=str(PF),proof_only_diff_sha256=sha(PF),local_summary=str(Summary),local_summary_sha256=sha(Summary))
p['command']=op['command'][:10]+[x for m in mods for x in['-norec','ConLeche.'+m]]
p.update(kernel_log='verification/logs/'+S+'-native-kernel-attempt1.log',audit_receipt=str(L/(S+'-native-kernel-attempt1-receipt.json')),stdoutstderr=str(L/(S+'-native-kernel-attempt1-stdoutstderr.log')),audited_objects_output=str(L/(S+'-native-kernel-attempt1-objects.json')),expected_checkpoint='verification/logs/'+S+'-closure-checkpoint.json')
for z in[R/p['kernel_log'],Path(p['audit_receipt']),Path(p['stdoutstderr']),Path(p['audited_objects_output']),R/p['expected_checkpoint']]:assert not z.exists(),z
evidence=set(z for z in L.glob(S+'-*')if z.is_file()and z not in[P,H]);p['evidence_files']={str(z.relative_to(R)):sha(z)for z in sorted(evidence)}
p['kernel_invocation']=[p['python_executable']['path'],str(H),'--audit'];p['review_invocation']=[p['python_executable']['path'],str(H),'--review-only'];save(P,p)
print(json.dumps({'proposal_sha256':sha(P),'helper_sha256':sha(H),'source_plan_sha256':sha(SP),'summary_sha256':sha(Summary),'final_source_diff_sha256':sha(DF),'proof_only_diff_sha256':sha(PF),'evidence_files':len(p['evidence_files']),'new_objects':objects,'changed_proof_body_numbers':changed},indent=2))
