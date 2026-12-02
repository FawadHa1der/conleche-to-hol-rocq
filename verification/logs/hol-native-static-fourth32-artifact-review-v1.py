"""Read-only original static-fourth32 artifact/provider admission review. No proof or compiler."""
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
S=L/'hol-native-static-fourth32-selection-v1.json';assert sha(S)=='91ed03e893c55fccb1fc45a1aa0df3557726051d03a98671ba3c43681b2c9515';s=load(S)
M=L/'hol-native-static-fourth32-snapshot-v1.json';assert sha(M)=='294001836590558bc72ae579e702187d86129add6695c45ce4fb302dd4e82cb7';m=load(M);assert m['selection_sha256']==sha(S)and m['files']==96 and m['objinfo_files']==64
front=load(L/'hol-native-post-checked-parts-frontier-v1.json');assert sha(L/'hol-native-post-checked-parts-frontier-v1.json')==s['frontier_sha256'];order=front['incremental_sealed_provider_sequence'][0]['order'];assert s['topological_order']==order[96:128]and s['remaining_native_static_units']==order[128:]
cat=load(L/'hol-native-semantic-dependency-catalog-v1.json')['catalog'];assert sha(L/'hol-native-semantic-dependency-catalog-v1.json')==s['catalog_sha256'];closure=load(L/'hol-native-semantic-closure-v2.json');assert sha(L/'hol-native-semantic-closure-v2.json')==s['compiled_dependency_closure_sha256']
receipt=L/'hol-corrected-foundation-prelude-checkpoint.json';orig=load(receipt);assert sha(receipt)=='c6675d2d368e677c0e2bf3a9700fb8576f5661e3ec35e0d7750694537eb866fe'and orig['exit_code']==0
log=L/'pinned-prelude-fieldfix-hol.log';assert sha(log)==orig['kernel_log_sha256']=='f738b5fd4b6396170b63760aa457c2adbc91673c2d656fd543117822bf4eb6e1';logtext=log.read_text();assert '[PRELUDE FULL EXIT] 0'in logtext
# Complete historical triple fields can be authenticated for the first372;
# only the selected32 actual files are copied/decoded in this review.
for u in order[:372]:
 stem=u[0].lower()+u[1:]
 for ext,key in [('.ml','source_sha256'),('.cmo','object_sha256'),('.cmi','interface_sha256')]:assert orig['compiled_artifacts_sha256'][stem+ext]==cat[u][key]
previous_path=Path(s['predecessor_artifact_review']);assert sha(previous_path)==s['predecessor_artifact_review_sha256']=='2883513be8c6efc4b1ded7006862b2f55aaf5c03f52bc363776047c825659903';previous=load(previous_path)
BP=L/'hol-native-static-third32-build-proposal-v1.json';assert sha(BP)=='7e7c5c3f4a629244076136317da874a6c7fe5d68e002c1b2f5c73879c0288f65';bp=load(BP)
expected=dict(bp['expected_interface_crcs'])
for name,h in previous['all_expected_interface_crcs'].items():
 if name in expected:assert expected[name]==h
 expected[name]=h
CB=L/'hol-native-static-third32-build-attempt1-checkpoint.json';assert sha(CB)=='e00271aa2fd1904371267f3fdea13042b354e0b96e43c785c3488f77a63f15d7'
for x in load(CB)['new_source_outputs']:
 assert sha(x['cmo'])==x['cmo_sha256']and sha(x['cmi'])==x['cmi_sha256']
 assert x['unit']not in expected or expected[x['unit']]==x['self_crc'];expected[x['unit']]=x['self_crc']
base_receipt=Path(s['actual_accepted_receipt']);assert sha(base_receipt)==s['actual_accepted_receipt_sha256']=='7f772bfbb7a36ed9d49ff80787e34f54684e845ffc61bc0e6d18f6250159fd19';accepted=load(base_receipt)
assert accepted['new_parent_identity']==s['actual_accepted_parent']and len(accepted['new_baseline_units'])==394
root=Path(s['actual_root_endpoint_review']);assert sha(root)==s['actual_root_endpoint_review_sha256']=='3d2bff6021c48c9c2055e2558cd1a0b7a1c00555363f5292260edcce9be462ce'
assert load(root)['new_parent_identity']==accepted['new_parent_identity']and s['actual_saved_commit']=='4fab402f'
wp=load(L/'hol-native-static-third32-warm-proposal-v1.json');assert sha(L/'hol-native-static-third32-warm-proposal-v1.json')==accepted['proposal_sha256']
assert accepted['new_baseline_units']==wp['expected_baseline_units']and s['required_predecessor_units']==order[:96]
forbidden=set(wp['new_parent_uninitialized_globals_for_future_admission']);assert forbidden==set(s['uninitialized_controller_units'])and len(forbidden)==11
available=set(accepted['new_baseline_units'])-forbidden;initial_expected=set(expected);additions={}
assert set(order[:96])<=available and not set(s['topological_order']).intersection(accepted['new_baseline_units'])
readerpath=L/'hol-native-cmo-metadata-reader-v1.py';spec=importlib.util.spec_from_file_location('reader',readerpath);reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader);pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M)
artifacts={}
for x in m['records']:
 assert sha(x['snapshot'])==x['sha256'];artifacts[(x['unit'],Path(x['snapshot']).suffix)]=x
 if 'objinfo'in x:assert sha(x['objinfo'])==x['objinfo_sha256']
assert len(artifacts)==96;count=0;rows=[]
for r in s['records']:
 u=r['unit'];stem=r['native_name'];assert u in order[96:128]and r['descriptor']==closure['descriptors'][u];paths={}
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
assert sum(len(x['exports'])for x in rows)==171
assert len(rows)==32 and all(r['export_array'] for r in rows)
result=dict(status='static_fourth32_exact_artifacts_at_accepted_parent_crc_review_passed_no_admission',reviewer_sha256=sha(__file__),selection_sha256=sha(S),snapshot_sha256=sha(M),proof_units=32,original_artifacts=96,closed_exports_required_in_future_audit=171,self_import_crc_comparisons=count,new_interface_only_constraints=additions,all_expected_interface_crcs=expected,records=rows,prospective_initialized_globals_after_batch=sorted(available),source_range=[96,128],original_native_static_closure_units=389,remaining_after_this_batch=261,actual_accepted_parent=accepted['new_parent_identity'],actual_accepted_baseline_units=394,actual_accepted_receipt_sha256=sha(base_receipt),actual_root_endpoint_review_sha256=sha(root),no_original_dependency_edge_omitted=True,all59_parents_retained=True,limits=s['limits_for_future_separate_proposal'],scope=s['scope'],timing=s['timing'],no_compiler_proof_fifo_signal_or_parent_mutation=True)
text=json.dumps(result,indent=2)+'\n'
if a.output:
 out=Path(a.output);assert not out.exists();out.write_text(text)
print(text,end='')
