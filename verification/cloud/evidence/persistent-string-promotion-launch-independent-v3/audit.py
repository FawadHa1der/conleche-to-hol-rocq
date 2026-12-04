"""Independent repository-only review of694 V3 source/request metadata."""
import copy,hashlib,json,pathlib,re
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence/persistent-string-promotion-launch-independent-v3';P=C/'evidence/persistent-string-promotion-launch-source-v3';checked={}
def read(p):
 p=pathlib.Path(p);p=p if p.is_absolute() else R/p;assert p.is_relative_to(R) and p.suffix in {'.v','.json','.py','.md','.diff','.patch'},p
 b=p.read_bytes();h=hashlib.sha256(b).hexdigest();assert str(p) not in checked or checked[str(p)]==h;checked[str(p)]=h;return b
def H(p):return hashlib.sha256(read(p)).hexdigest()
def J(p):return json.loads(read(p))
def pin(p,h):assert H(p)==h,(str(p),H(p),h)
def strip(s):
 out=[];i=0;depth=0
 while i<len(s):
  if s[i:i+2]=='(*':depth+=1;out.append('  ');i+=2
  elif depth and s[i:i+2]=='*)':depth-=1;out.append('  ');i+=2
  elif depth:out.append('\n' if s[i]=='\n' else ' ');i+=1
  else:out.append(s[i]);i+=1
 assert depth==0;return ''.join(out)
def imports(s):
 result=set()
 for m in re.finditer(r'\b(?:From\s+(\S+)\s+)?Require\s+(?:Import\s+|Export\s+)?([^.;]+)\.',strip(s)):
  if m.group(1)in(None,'ConLeche'):result.update(m.group(2).split())
 return sorted(result)
cp=C/'persistent-string-promotion-launch-candidate-v3.json';pin(cp,'b1648a6a4f33918d39322c8709b8c41fcaae8f850d129d17dfbe3dc7a432b2a5');pin(P/'manifest.json','cf493409d23de8a6ad8220041be1bb1f06029386451671a0449a302115970e08');c=J(cp);m=J(P/'manifest.json')
for p,h in m['files'].items():pin(p,h)
for p,h in c['reviewed_controls_sha256'].items():pin(p,h)
assert J(P/'reviewed-controls-before.json')==J(P/'reviewed-controls-after.json')==c['reviewed_controls_sha256']
old=J(C/'persistent-string-promotion-launch-candidate-v2.json');peer=J(C/'persistent-string-promotion-launch-independent-review-v2.json');pin(C/'persistent-string-promotion-launch-independent-review-v2.json','8fc5d8a6913ad5ad2c0fc3386f3f79efddaef2330eb17daf99c48f52976d3a61');assert peer['source_review_pass'] is True
plan=J(C/'persistent-string-promotion-linux-dependencies-v3.json');oldplan=J(C/'persistent-string-promotion-linux-dependencies-v2.json');pins=J(C/'persistent-string-promotion-linux-source-pins-v3.json');oldpins=J(C/'persistent-string-promotion-linux-source-pins-v2.json')
pin(C/'persistent-string-promotion-linux-dependencies-v3.json',c['plan_sha256']);pin(C/'persistent-string-promotion-linux-source-pins-v3.json',c['source_pins_sha256'])
name='AguaLArenaTypedNamePersistentOps';oldsha='d888115241b22c1cfad175bf0dd973c9343d11eab162e0fd7ad5042b5f1a289a';newsha='805e7aaf0b864bbbebafe7e19dac2c90dfbd36c84af9e524b2be1891e8f785a9'
revert=copy.deepcopy(plan);revert['modules'][name]['sha256']=oldsha;assert revert==oldplan
revertpins=dict(pins);revertpins[name]=oldsha;assert revertpins==oldpins;assert pins=={n:r['sha256']for n,r in plan['modules'].items()};assert pins[name]==newsha
assert pins['AguaLArenaNameLiveSliceFrame']=='3e78d1fa9113b13d221a9d20afe18c8d2170bdaf3ed6fbe0bbbb7799e35b4d1d'
delta=J(P/'source-delta.json');before=read(P/'proof-before.v');after=read(P/'proof-after.v');assert before.count(delta['old_proof_step'].encode())==1;assert before.replace(delta['old_proof_step'].encode(),delta['new_proof_step'].encode())==after==read(delta['new_source']);assert before==read(delta['old_source_snapshot']);assert hashlib.sha256(before).hexdigest()==oldsha and hashlib.sha256(after).hexdigest()==newsha
pin(C/'name-persistent-fresh-argument-repair-v1.json','a91ce5ef59683e3a25e403cc2a156fe076b9a6fa0ebd1b64b31bc48e65352e96');pin(delta['helper_source'],delta['helper_source_sha256']);pin(delta['analogous_existing_source'],delta['analogous_existing_source_sha256'])
# Removing proof bodies exposes identical declarations, definitions, imports and assumption commands.
remove=lambda s:re.sub(r'\bProof\..*?\bQed\.', 'Proof. Qed.',s,flags=re.S)
assert remove(before.decode())==remove(after.decode())
mods=plan['modules'];order=plan['order'];assert len(mods)==len(order)==len(set(order))==694 and set(mods)==set(order);assert plan['targets']==oldplan['targets']==c['targets'];assert sum(len(r['imports'])for r in mods.values())==6675
at={n:i for i,n in enumerate(order)};assert all(d in mods and at[d]<at[n]for n,r in mods.items()for d in r['imports']);reachable=set()
def reach(n):
 if n in reachable:return
 reachable.add(n)
 for d in mods[n]['imports']:reach(d)
for n in plan['targets']:reach(n)
assert reachable==set(order)
hashes=J(P/'current-source-hashes-before.json');assert hashes==J(P/'current-source-hashes-after.json');external={};local=0
for n,row in mods.items():
 p=pathlib.Path(row['path']);p=p if p.is_absolute()else R/p;assert hashes[str(p)]==row['sha256']
 if p.is_relative_to(R):pin(p,row['sha256']);assert imports(read(p).decode())==row['imports'];local+=1
 else:assert p.parent==pathlib.Path('/workspace/.proof-native/linux-generated') and p.suffix=='.v';assert oldplan['modules'][n]==row;external[str(p)]=row['sha256']
assert local==691 and len(external)==3
originreview=J(C/'evidence/partial583-independent-v1/actual-review-v1.json');pin(C/'evidence/partial583-independent-v1/actual-review-v1.json',c['original_partial583_independent_review_sha256']);chains=originreview['all_source_object_copy_compilation_chains'];assert len(chains)==583
inv=J(C/'evidence/name-physical-reflag-launch-source-v2/verified-origin-source-object-hashes.json');assert inv==J(C/'evidence/name-physical-reflag-launch-source-v1/verified-origin-source-object-hashes.json') and len(inv)==1154
origin='/workspace/.proof-native/linux-push-writer-partial583-v1';deriv=J(R/c['reuse_derivation']['path']);pin(R/c['reuse_derivation']['path'],c['reuse_derivation']['sha256']);oldderiv=J(R/old['reuse_derivation']['path']);assert deriv['origin_candidate_metadata']==oldderiv['origin_candidate_metadata'];rows={}
for n,r in chains.items():
 if n not in mods:continue
 assert r['source_sha256']==oldplan['modules'][n]['sha256']
 rows[n]={'source_sha256':r['source_sha256'],'object_sha256':r['object_sha256'],'imports':oldplan['modules'][n]['imports']}
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert inv[origin+'/'+n+ext]==r[key]
assert rows==deriv['origin_candidate_metadata'];reuse=set()
for n in order:
 r=rows.get(n)
 if r and r['source_sha256']==mods[n]['sha256'] and set(r['imports'])==set(mods[n]['imports']) and set(r['imports'])<=reuse:reuse.add(n)
fresh=[n for n in order if n not in reuse];assert len(reuse)==577 and len(fresh)==117 and name in fresh;assert sorted(reuse)==c['source_topology_reuse_candidates']==old['source_topology_reuse_candidates'];assert fresh==c['fresh_compile_in_order']==old['fresh_compile_in_order']
assert c['resource_contract']==old['resource_contract'] and c['kernel_policy']==old['kernel_policy'] and c['python']==old['python'] and c['launcher_environment']==old['launcher_environment'];assert c['driver_sha256']==old['driver_sha256']=='0e7ad07f9dd7793d0dafed45026bcf71df2aff287386f9954a8e5a60d3590417'
argv=c['command_argv'];oldargv=old['command_argv'];assert len(argv)==len(oldargv)==26;assert argv[:2]==oldargv[:2];changes=[]
for i in range(2,len(argv),2):
 assert argv[i]==oldargv[i]
 if argv[i+1]!=oldargv[i+1]:changes.append(argv[i])
assert changes==['--plan','--source-pins','--build'];assert argv[15]=='/workspace/.proof-native/linux-persistent-string-promotion-v3'
req={'source_root':[]};numeric={'compile_seconds','compile_rss_gib','audit_seconds','audit_rss_gib','reserve_gib'}
for i in range(2,len(argv),2):
 k=argv[i][2:].replace('-','_');v=argv[i+1]
 if k=='source_root':req[k].append(v)
 else:assert k not in req;req[k]=float(v)if k in numeric else v
req['resource_contract']=c['resource_contract'];assert req==c['outer_request_expected'];raw=(json.dumps(req,sort_keys=True,indent=2)+'\n').encode();assert raw==read(R/c['outer_request_expected_file']);assert hashlib.sha256(raw).hexdigest()==c['outer_request_expected_sha256']=='592984bd8831e0002d00699b3229ab5dbd67dd9ed8baa8dd2d4bbf86b1704910'
assert req['partial_result']==origin+'/partial-result.json' and req['partial_result_sha256']==old['partial_certificate_sha256']==c['partial_certificate_sha256'];assert all(type(req[k])is float for k in numeric)
schedule=J(R/c['fresh_compile_policy']['per_source_schedule']);oldsch=J(R/old['fresh_compile_policy']['per_source_schedule']);assert set(schedule)==set(fresh);assert {n for n in schedule if schedule[n]!=oldsch[n]}=={name};assert schedule[name]['policy']==oldsch[name]['policy'];assert schedule[name]['source_sha256']==newsha
assert c['fresh_compile_policy']['exceptions']==old['fresh_compile_policy']['exceptions'] and len(c['fresh_compile_policy']['exceptions'])==3;assert c['fresh_compile_policy']['baseline_modules']==114
f5=[p for p in c['reviewed_controls_sha256']if 'name-promotion-reader-f5-'in p];assert len(f5)>=10
for flag in ['ready','actual_job_started','execution_authorization','proof_acceptance','full_port_complete','proof_lock_acquired','proof_tools_executed']:assert c[flag]is False
snapshot=dict(checked)
for p,h in snapshot.items():pin(p,h)
assert checked==snapshot
result={'schema':'persistent_string_promotion694_v3_independent_repository_audit_v1','repository_files_rehashed_before_after':len(checked),'local_source_modules_rehashed_import_parsed':local,'external_generated_modules_metadata_only':external,'source_modules':694,'import_edges':6675,'exact_one_proof_step_delta':True,'declarations_definitions_imports_assumption_commands_unchanged':True,'old_NameKind_annotation_retained':True,'source_topology_targets_order_unchanged':True,'original583_metadata':583,'original_source_object_inventory':1154,'derived_reuse':577,'derived_fresh':117,'fresh_baseline':114,'exact_source_exceptions':3,'resource_contract_unchanged':True,'three_argv_path_deltas_only':True,'expected_request_sha256':c['outer_request_expected_sha256'],'historical150_control_pins_preserved':True,'historical_F5_references_bound':len(f5),'current_external_artifact_or_process_reads':False,'proof_tools_or_lock':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
for n,d in [('checked-inputs.json',checked),('audit.json',result)]:
 with(E/n).open('x')as f:json.dump(d,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'repository_files':len(checked),'local_sources':local,'source_modules':694,'edges':6675,'reuse':577,'fresh':117,'expected_request':c['outer_request_expected_sha256']}))
