#!/usr/bin/env python3
"""Independent repository-only source/metadata review; imports no proof driver."""
import ast,copy,datetime,hashlib,json,pathlib,re
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence/persistent-string-promotion-launch-independent-v2';E.mkdir(exist_ok=True)
seen={}
def bytes_at(p):
 p=pathlib.Path(p);assert p.is_relative_to(R),('repository-only',str(p));assert p.suffix in {'.v','.md','.json','.py','.diff','.patch'},p
 b=p.read_bytes();h=hashlib.sha256(b).hexdigest();assert str(p) not in seen or seen[str(p)]==h,('changed',str(p));seen[str(p)]=h;return b
def h(p):return hashlib.sha256(bytes_at(p)).hexdigest()
def j(p):return json.loads(bytes_at(p))
def anchor(p,sha):assert h(p)==sha,(str(p),h(p),sha)
def out(name,d):(E/name).write_text(json.dumps(d,indent=2,sort_keys=True)+'\n')
def strip_comments(s):
 out=[];i=0;depth=0
 while i<len(s):
  if s[i:i+2]=='(*':depth+=1;out.append('  ');i+=2
  elif depth and s[i:i+2]=='*)':depth-=1;out.append('  ');i+=2
  elif depth:out.append('\n' if s[i]=='\n' else ' ');i+=1
  else:out.append(s[i]);i+=1
 assert depth==0;return ''.join(out)
def imports(s):
 result=set()
 for m in re.finditer(r'\b(?:From\s+(\S+)\s+)?Require\s+(?:Import\s+|Export\s+)?([^.;]+)\.',strip_comments(s)):
  if m.group(1) in (None,'ConLeche'):result.update(m.group(2).split())
 return sorted(result)
cp=C/'persistent-string-promotion-launch-candidate-v2.json';mp=C/'evidence/persistent-string-promotion-launch-source-v2/manifest.json'
anchor(cp,'668b73a46e6c29d4236b3321c9f4f0cc3cd21349e0bed5f4680c2af24196f727');anchor(mp,'d8f380748f0549a08fc3902bb49b9ac5fefa85c9ac123f0b4b3e6ad5d5953e76')
c=j(cp);m=j(mp)
for p,sha in m['files'].items():anchor(R/p,sha)
for p,sha in c['reviewed_controls_sha256'].items():anchor(p,sha)
source_packet=C/'evidence/persistent-string-promotion-launch-source-v2'
assert j(source_packet/'reviewed-controls-before.json')==j(source_packet/'reviewed-controls-after.json')==c['reviewed_controls_sha256']
prior_f4=C/'name-promotion-memo-f4-independent-source-review-v1.json';anchor(prior_f4,'6645cf5de9f19838c7d0c369065bf245feddaf689d8b07ea44ceb5a53b828be8');historical=j(prior_f4)['checked_files']
# Explicitly retain old751/739/696/694/855 plan/pin metadata. Do not rehash their old source closure.
old_control_paths=[p for p in historical if p.endswith('.json') and any(tag in p for tag in ['persistent-anon-f3-linux-','persistent-number-f2-linux-','persistent-name-f1-linux-','persistent-string-promotion-linux-','name-promotion-memo-f4-linux-'])]
assert len(old_control_paths)==10
for p in old_control_paths:anchor(p,historical[p])
old=j(C/'persistent-string-promotion-launch-candidate-v1.json');plan=j(C/'persistent-string-promotion-linux-dependencies-v2.json');oldplan=j(C/'persistent-string-promotion-linux-dependencies-v1.json');pins=j(C/'persistent-string-promotion-linux-source-pins-v2.json');oldpins=j(C/'persistent-string-promotion-linux-source-pins-v1.json')
assert h(C/'persistent-string-promotion-linux-dependencies-v2.json')==c['plan_sha256'];assert h(C/'persistent-string-promotion-linux-source-pins-v2.json')==c['source_pins_sha256']
changed='AguaLArenaNameLiveSliceFrame';newsha='3e78d1fa9113b13d221a9d20afe18c8d2170bdaf3ed6fbe0bbbb7799e35b4d1d';oldsha='bccf4d56c8ac60dd1d999ee49ec982baf29b27998cc66a7008d47a109c21dc94'
comparison=copy.deepcopy(plan);comparison['modules'][changed]['sha256']=oldsha;assert comparison==oldplan
pp=dict(pins);pp[changed]=oldsha;assert pp==oldpins;assert pins=={n:row['sha256'] for n,row in plan['modules'].items()}
delta=j(source_packet/'source-delta.json');before=bytes_at(source_packet/'annotation-before.v');after=bytes_at(source_packet/'annotation-after.v')
assert hashlib.sha256(before).hexdigest()==oldsha and hashlib.sha256(after).hexdigest()==newsha
assert before.count(delta['old_header'].encode())==1;assert before.replace(delta['old_header'].encode(),delta['new_header'].encode())==after==bytes_at(R/'rocq/AguaLArenaNameLiveSliceFrame.v')
assert bytes_at(delta['old_source_snapshot'])==before
anchor(delta['helper_source'],delta['helper_source_sha256']);helper=bytes_at(delta['helper_source']).decode();assert 'Fixpoint nDenoteAux (st:NStore) (fuel:nat) (h:handle NameKind)' in helper
assert 'denoteMemorySyntaxName m fuel(encode h)=nDenoteAux st fuel h.' in helper
sourcehashes=j(source_packet/'current-source-hashes-before.json');assert sourcehashes==j(source_packet/'current-source-hashes-after.json')
mods=plan['modules'];order=plan['order'];assert len(mods)==len(order)==len(set(order))==694 and set(mods)==set(order)
assert plan['targets']==c['targets']==oldplan['targets'];assert sum(len(r['imports']) for r in mods.values())==6675
position={n:i for i,n in enumerate(order)};assert all(d in mods and position[d]<position[n] for n,r in mods.items() for d in r['imports'])
closure=set()
def visit(n):
 if n in closure:return
 closure.add(n)
 for d in mods[n]['imports']:visit(d)
for target in plan['targets']:visit(target)
assert closure==set(order)
external={};local_count=0
for n,row in mods.items():
 p=pathlib.Path(row['path']);p=p if p.is_absolute() else R/p
 assert sourcehashes[str(p)]==row['sha256']
 if p.is_relative_to(R):
  anchor(p,row['sha256']);assert imports(bytes_at(p).decode())==row['imports'],n;local_count+=1
 else:
  # Restricted to repository evidence; the previous frozen audit read the same exact generated sources.
  assert p.parent==pathlib.Path('/workspace/.proof-native/linux-generated') and p.suffix=='.v'
  assert historical[str(p)]==row['sha256'];external[str(p)]=row['sha256']
assert local_count==691 and len(external)==3
# Original partial583 chain is metadata, never a request to open its external paths.
originreview=j(C/'evidence/partial583-independent-v1/actual-review-v1.json');assert h(C/'evidence/partial583-independent-v1/actual-review-v1.json')==c['original_partial583_independent_review_sha256']
chains=originreview['all_source_object_copy_compilation_chains'];assert len(chains)==583
origin='/workspace/.proof-native/linux-push-writer-partial583-v1'
assert originreview['certificate_sha256']==c['partial_certificate_sha256']=='66f46c735d8d13b1565851f8d26a5ce6fa25e976f2dcf450d5b5e37cc2102ec3'
addendum=j(C/'name-physical-reflag-launch-v2-original-anchor-addendum-v1.json');assert h(C/'name-physical-reflag-launch-v2-original-anchor-addendum-v1.json')=='b10264082de4a1fb342c339511b0f70932fe37cca3bb8f63808a9f96240a1d72'
for p,sha in addendum['inputs_sha256'].items():anchor(p,sha)
inv1=j(C/'evidence/name-physical-reflag-launch-source-v1/verified-origin-source-object-hashes.json');inv2=j(C/'evidence/name-physical-reflag-launch-source-v2/verified-origin-source-object-hashes.json');assert inv1==inv2 and len(inv1)==1154
prior_manifest=j(C/'evidence/name-physical-reflag-launch-source-v1/manifest.json')
assert prior_manifest['files']['verification/cloud/evidence/name-physical-reflag-launch-source-v1/verified-origin-source-object-hashes.json']==h(C/'evidence/name-physical-reflag-launch-source-v1/verified-origin-source-object-hashes.json')
old_derivation=j(C/'evidence/persistent-string-promotion-launch-source-v1/original583-reuse-derivation.json');derivation=j(R/c['reuse_derivation']['path']);assert h(R/c['reuse_derivation']['path'])==c['reuse_derivation']['sha256']
assert derivation['origin_candidate_metadata']==old_derivation['origin_candidate_metadata']
origin_rows={}
for n,row in chains.items():
 if n not in mods:continue
 assert oldplan['modules'][n]['sha256']==row['source_sha256']
 origin_rows[n]={'source_sha256':row['source_sha256'],'object_sha256':row['object_sha256'],'imports':oldplan['modules'][n]['imports']}
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert inv2[origin+'/'+n+ext]==row[key]
assert origin_rows==derivation['origin_candidate_metadata'];assert len(origin_rows)==577
reused=set()
for n in order:
 row=origin_rows.get(n)
 if row and row['source_sha256']==mods[n]['sha256'] and set(row['imports'])==set(mods[n]['imports']) and set(row['imports'])<=reused:reused.add(n)
fresh=[n for n in order if n not in reused];assert len(reused)==577 and len(fresh)==117
assert sorted(reused)==c['source_topology_reuse_candidates']==derivation['source_topology_reuse_candidates'];assert fresh==c['fresh_compile_in_order']==derivation['fresh_compile_in_order'];assert changed in fresh
assert set(chains)-set(mods)==set(derivation['excluded_original_modules'])
# Literal launch changes only the three authorized destinations/inputs.
argv=c['command_argv'];assert argv[:2]==['python3',str(C/'rocq_extend_partial_v3.py')]
oldargv=old['command_argv'];assert len(argv)==len(oldargv)
changed_options={}
for i in range(2,len(argv),2):
 assert argv[i]==oldargv[i]
 if argv[i+1]!=oldargv[i+1]:changed_options[argv[i]]=(oldargv[i+1],argv[i+1])
assert set(changed_options)=={'--plan','--source-pins','--build'}
assert changed_options['--build'][1]=='/workspace/.proof-native/linux-persistent-string-promotion-v2'
numeric={'compile_seconds','compile_rss_gib','audit_seconds','audit_rss_gib','reserve_gib'};request={'source_root':[]}
for i in range(2,len(argv),2):
 key=argv[i][2:].replace('-','_');value=argv[i+1]
 if key=='source_root':request[key].append(value)
 else:assert key not in request;request[key]=float(value) if key in numeric else value
request['resource_contract']=c['resource_contract'];assert request==c['outer_request_expected'];assert all(type(request[n]) is float for n in numeric)
requestbytes=(json.dumps(request,indent=2,sort_keys=True)+'\n').encode();assert requestbytes==bytes_at(R/c['outer_request_expected_file']);assert hashlib.sha256(requestbytes).hexdigest()==c['outer_request_expected_sha256']=='6e58dc6ba460f6b4997e54a045a6d812771580b93c1c471a4d54f77059d29a91'
assert c['resource_contract']==old['resource_contract'] and c['kernel_policy']==old['kernel_policy'] and c['python']==old['python']
assert c['launcher_environment']==old['launcher_environment']=={'PYTHONDONTWRITEBYTECODE':'1'}
# Parse literal policies without importing/executing the proof producer or helper.
tree=ast.parse(bytes_at(C/'rocq_extend_partial_v3.py'))
def safe(node):
 if isinstance(node,ast.Constant):return node.value
 if isinstance(node,ast.List):return [safe(x) for x in node.elts]
 if isinstance(node,ast.Dict):return {safe(k):safe(v) for k,v in zip(node.keys,node.values)}
 if isinstance(node,ast.BinOp) and isinstance(node.op,(ast.Mult,ast.Pow)):return safe(node.left)*safe(node.right) if isinstance(node.op,ast.Mult) else safe(node.left)**safe(node.right)
 raise ValueError(ast.dump(node))
constants={}
for item in tree.body:
 if isinstance(item,ast.Assign) and len(item.targets)==1 and isinstance(item.targets[0],ast.Name) and item.targets[0].id in ['EXCEPTION','LINUX_PENDING_SOURCE_PINS','PROFILE']:constants[item.targets[0].id]=safe(item.value)
assert constants['PROFILE']==c['resource_contract']['fixed_arguments'];assert constants['EXCEPTION']==c['resource_contract']['exact_source_exception']
assert constants['LINUX_PENDING_SOURCE_PINS']=={v['module']:v['source_sha256'] for v in c['resource_contract']['linux_pending_source_exceptions']}
G=1024**3
def policy(seconds,rss):return {'timeout_seconds':seconds,'rss_cap_bytes':rss,'reserve_bytes':7*G,'sampling_seconds':0.1,'admission':'headroom >= RSS cap + reserve','live':'headroom >= reserve; summed process-group RSS <= cap','warning':'sampling is not an allocation reservation or hard cgroup limit'}
for key,seconds,rss in [('baseline_compile_policy',300,4*G),('dependency_policy',120,G),('historical_compile_policy',45,384*1024**2),('recursive_kernel_policy',3600,4*G)]:assert c['resource_contract'][key]==policy(seconds,rss)
assert c['kernel_policy']==policy(3600,4*G)
dep_tree=ast.parse(bytes_at(C/'rocq_dependencies.py'));historical_modules=[]
for item in dep_tree.body:
 if isinstance(item,ast.Assign) and len(item.targets)==1 and isinstance(item.targets[0],ast.Name) and item.targets[0].id in ('PUSH','WRITER'):historical_modules+=ast.literal_eval(item.value)
assert historical_modules
schedule=j(R/c['fresh_compile_policy']['per_source_schedule']);oldschedule=j(R/old['fresh_compile_policy']['per_source_schedule']);assert set(schedule)==set(fresh)
exceptions={}
for n in fresh:
 expected=policy(45,G) if constants['LINUX_PENDING_SOURCE_PINS'].get(n)==mods[n]['sha256'] else policy(300,4*G)
 assert n not in historical_modules or n in constants['LINUX_PENDING_SOURCE_PINS'];assert n!=constants['EXCEPTION']['module']
 assert schedule[n]=={'source_sha256':mods[n]['sha256'],'policy':expected}
 assert schedule[n]['policy']==oldschedule[n]['policy']
 if expected==policy(45,G):exceptions[n]=schedule[n]
 elif n!=changed:assert schedule[n]==oldschedule[n]
assert len(exceptions)==3 and exceptions==c['fresh_compile_policy']['exceptions'];assert c['fresh_compile_policy']['baseline_modules']==114
assert {n for n in schedule if schedule[n]!=oldschedule[n]}=={changed}
for flag in ['ready','actual_job_started','execution_authorization','proof_acceptance','full_port_complete','proof_lock_acquired','proof_tools_executed']:assert c[flag] is False
before=dict(seen)
for p,sha in before.items():anchor(p,sha)
assert seen==before
out('checked-inputs.json',seen)
out('audit.json',{'schema':'persistent_string_promotion694_v2_independent_repository_audit_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'repository_files_rehashed_before_after':len(seen),'repository_source_modules_rehashed_and_import_parsed':local_count,'external_generated_sources_checked_only_against_frozen_repository_evidence':external,'source_modules':694,'local_import_edges':6675,'same_order_targets_and_only_one_source_hash_changed':True,'exact_single_NameKind_annotation':True,'original583_metadata_entries':583,'original_source_object_inventory_entries':1154,'derived_original_reuse':577,'derived_fresh':117,'fresh_baseline':114,'fresh_exact_exceptions':exceptions,'kernel_policy':c['kernel_policy'],'literal_argv_changed_only_plan_pins_build':True,'exact_request_float_types_and_bytes':True,'request_sha256':c['outer_request_expected_sha256'],'old694_696_739_751_855_plan_pin_controls_unchanged':True,'historical_source_controls_checked':old_control_paths,'current_external_sources_objects_runtime_or_receipts_read':False,'proof_tools_executed':False,'execution_authorization':False,'ready':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'checked_repository_files':len(seen),'local_sources':local_count,'generated_sources_evidence_only':len(external),'original_reuse':577,'fresh':117,'request_sha256':c['outer_request_expected_sha256']}))
