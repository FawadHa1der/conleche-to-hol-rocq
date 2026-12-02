"""Read-only original static32 artifact/provider admission review. No proof or compiler."""
from pathlib import Path
import argparse,hashlib,json,re,importlib.util,subprocess
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def load(p):return json.loads(Path(p).read_text())
ap=argparse.ArgumentParser();ap.add_argument('--output');a=ap.parse_args()
S=L/'hol-native-static32-selection-v1.json';assert sha(S)=='55c2a3af8d0bd62476754df3a44c3ec7e06f855531372b4407d1a72647135601';s=load(S)
M=L/'hol-native-static32-snapshot-v1.json';assert sha(M)=='40671593436d8f1c3081d7750a653fed1b785d027c3d16e9aee5bb018785b2cc';m=load(M);assert m['selection_sha256']==sha(S)and m['files']==96 and m['objinfo_files']==64
front=load(L/'hol-native-post-checked-parts-frontier-v1.json');assert sha(L/'hol-native-post-checked-parts-frontier-v1.json')==s['frontier_sha256'];order=front['incremental_sealed_provider_sequence'][0]['order'];assert s['topological_order']==order[:32]and s['remaining_native_static_units']==order[32:]
cat=load(L/'hol-native-semantic-dependency-catalog-v1.json')['catalog'];assert sha(L/'hol-native-semantic-dependency-catalog-v1.json')==s['catalog_sha256'];closure=load(L/'hol-native-semantic-closure-v2.json');assert sha(L/'hol-native-semantic-closure-v2.json')==s['compiled_dependency_closure_sha256']
receipt=L/'hol-corrected-foundation-prelude-checkpoint.json';orig=load(receipt);assert sha(receipt)=='c6675d2d368e677c0e2bf3a9700fb8576f5661e3ec35e0d7750694537eb866fe'and orig['exit_code']==0
log=L/'pinned-prelude-fieldfix-hol.log';assert sha(log)==orig['kernel_log_sha256']=='f738b5fd4b6396170b63760aa457c2adbc91673c2d656fd543117822bf4eb6e1';logtext=log.read_text();assert '[PRELUDE FULL EXIT] 0'in logtext
# Complete historical triple fields can be authenticated for the first372;
# only the first32 actual files are copied/decoded in this review.
for u in order[:372]:
 stem=u[0].lower()+u[1:]
 for ext,key in [('.ml','source_sha256'),('.cmo','object_sha256'),('.cmi','interface_sha256')]:assert orig['compiled_artifacts_sha256'][stem+ext]==cat[u][key]
proof4=load(L/'hol-native-checked-parts4-selection-v1.json');assert sha(L/'hol-native-checked-parts4-selection-v1.json')==s['required_predecessor_selection_sha256'];expected=dict(proof4['all_expected_interface_crcs']);initial_expected=set(expected);additions={};base=load(s['actual_parent_receipt']);assert sha(s['actual_parent_receipt'])==s['actual_parent_receipt_sha256'];forbidden=set(front['uninitialized_globals_excluded']);available=set(base['new_baseline_units'])-forbidden;available.update(proof4['topological_order']);assert len(base['new_baseline_units'])==282
readerpath=L/'hol-native-cmo-metadata-reader-v1.py';spec=importlib.util.spec_from_file_location('reader',readerpath);reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader);pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M)
artifacts={}
for x in m['records']:
 assert sha(x['snapshot'])==x['sha256'];artifacts[(x['unit'],Path(x['snapshot']).suffix)]=x
 if 'objinfo'in x:assert sha(x['objinfo'])==x['objinfo_sha256']
assert len(artifacts)==96;count=0;rows=[]
for r in s['records']:
 u=r['unit'];stem=r['native_name'];assert u in order[:32]and r['descriptor']==closure['descriptors'][u];paths={}
 for ext,key in [('.ml','source_sha256'),('.cmo','object_sha256'),('.cmi','interface_sha256')]:
  x=artifacts[(u,ext)];assert x['sha256']==r[key]==cat[u][key]==orig['compiled_artifacts_sha256'][stem+ext];paths[ext]=Path(x['snapshot'])
 assert sha(r['current_source'])==r['source_sha256'];text=paths['.ml'].read_text()
 if r['export_array']is None:
  assert u=='Source_basis_syntax'and r['exports']==['SOURCE_BASIS_DECLARATIONS','SOURCE_BASIS_NAMES']and r['original_markers']==[]
  assert re.findall(r'^let (\w+) =',text,re.M)==r['exports']
  assert 'new_recursive_definition basis_kind_RECURSION'in text and 'let SOURCE_BASIS_NAMES = prove'in text
 else:
  arrays=re.findall(r'let\s+(\w+_theorems)\s*=\s*\[(.*?)\];;',text,re.S);assert len(arrays)==1 and arrays[0][0]==r['export_array'];pairs=re.findall(r'"([A-Z0-9_]+)"\s*,\s*([A-Z0-9_]+)',arrays[0][1]);assert all(a==b for a,b in pairs)and[a for a,b in pairs]==r['exports']
  marks=re.findall(r'Printf\.printf\s+"(\[[^"\n]+ VERIFIED\]) %s\\n%!"',text);assert len(marks)==1;assert r['original_markers']==[marks[0]+' '+e+'\n'for e in r['exports']];assert all(logtext.count(x)==1 for x in r['original_markers'])
 raw=paths['.cmo'].read_bytes();desc=reader.unit(reader.Decoder(raw[int.from_bytes(raw[12:16],'big'):]).decode());assert desc==r['descriptor'];required=set(desc['required_initializers']+desc['relocation_get_compunits']+r['source_open_dependencies']);assert sorted(required)==r['all_required_initialized_globals']and required<=available and not(required&forbidden)
 imps={}
 for ext in ['.cmo','.cmi']:
  actual=subprocess.check_output([m['ocamlobjinfo'],str(paths[ext])],text=True,timeout=15);assert actual==Path(artifacts[(u,ext)]['objinfo']).read_text();imps[ext]={n:h for h,n in pat.findall(actual)}
  for n,h in imps[ext].items():
   if n in expected:assert expected[n]==h,(u,n,h,expected[n])
   else:expected[n]=h;additions[n]=h
   count+=1
 assert imps['.cmo'][u]==imps['.cmi'][u]and not(forbidden&set(imps['.cmo']))
 available.add(u);rows.append(dict(unit=u,source=str(paths['.ml']),source_sha256=sha(paths['.ml']),cmo=str(paths['.cmo']),cmo_sha256=sha(paths['.cmo']),cmi=str(paths['.cmi']),cmi_sha256=sha(paths['.cmi']),self_crc=imps['.cmo'][u],imports=imps['.cmo'],descriptor=desc,source_open_dependencies=r['source_open_dependencies'],exports=r['exports'],export_array=r['export_array']))
assert sum(len(x['exports'])for x in rows)==137
# Strict32-unit partitions retain all original edges. The last17 are kept as
# an explicit provenance-review frontier rather than silently admitted.
partitions=[]
for start in range(0,372,32):
 units=order[start:min(start+32,372)];partitions.append(dict(index=len(partitions)+1,start=start,stop=start+len(units),units=units,unit_count=len(units),original_triples_authenticated_to_prelude=True,actual_snapshot_available=start==0,isolated_native_timing_measured=False,execution_approved=False))
partitions.append(dict(index=len(partitions)+1,start=372,stop=389,units=order[372:],unit_count=17,catalog_missing_historical_interface_fields=[u for u in order[372:]if not cat[u].get('interface_sha256')],scope='Resolve exact original interface provenance or separately review source compilation with retained ABI. No historical bytes invented; no execution approval.'))
result=dict(status='static32_exact_artifacts_and_prospective_providers_verified_no_admission',reviewer_sha256=sha(__file__),selection_sha256=sha(S),snapshot_sha256=sha(M),proof_units=32,original_artifacts=96,closed_exports_required_in_future_audit=137,theorem_array_units=31,direct_value_unit='Source_basis_syntax',direct_value_historical_boundary='Two values have original source/compiled-triple/full-prelude execution provenance but no individual VERIFIED log or historical closure ledger. Fresh direct hyp/frees/three-axiom audit is mandatory.',self_import_crc_comparisons=count,new_interface_only_constraints=additions,all_expected_interface_crcs=expected,records=rows,prospective_initialized_globals_after_batch=sorted(available),original_native_static_closure_units=389,remaining_after_this_batch=357,original_triple_fields_authenticated_for_first372=True,conservative_partition=partitions,expected_first_batch_exports=137,actual_accepted_parent=base['new_parent_identity'],required_unreplayed_predecessor_units=proof4['topological_order'],no_narrowing_or_omitted_original_dependency_edges=True,no_current_warm4_acceptance_claim=True,limits_for_any_future_separate_proposal=dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456),scope=s['scope'],timing=s['timing'],no_compiler_proof_fifo_signal_or_parent_action=True)
text=json.dumps(result,indent=2)+'\n'
if a.output:
 out=Path(a.output);assert not out.exists();out.write_text(text)
print(text,end='')
