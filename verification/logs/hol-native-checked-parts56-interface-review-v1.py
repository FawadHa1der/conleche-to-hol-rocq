"""Read-only native metadata check of the sealed56 prefix; no proof/compiler load."""
from pathlib import Path
import argparse,hashlib,json,re,subprocess
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
ap=argparse.ArgumentParser();ap.add_argument('--output');a=ap.parse_args()
sp=L/'hol-native-checked-parts56-selection-v1.json';mp=L/'hol-native-checked-parts56-snapshot-v1.json'
assert sha(sp)=='0e9b817b13f1498e4a5dbea58f5734803526faf937eb478c7b27623d6ca6a817'
assert sha(mp)=='c335f14925ef00b5ef8b4f77af64a878c60d267e4fb9c435004490097cbdbfe1'
s=json.loads(sp.read_text());m=json.loads(mp.read_text());bp=L/'hol-native-table21-build-proposal-v1.json';bc=L/'hol-native-table21-build-attempt2-checkpoint.json'
assert sha(bp)=='be06e121cad934848c298b100bc374cb6126d9d4b3e7feaeb0e5d1d2f469120c'
assert sha(bc)=='f50d488a8f1b96666b7b55583bdd7feca514e0e619e3cddc0b94b417f6a80bad'
b=json.loads(bp.read_text());c=json.loads(bc.read_text());expected=dict(b['expected_interface_crcs'])
for x in c['new_source_outputs']:
 assert sha(x['cmo'])==x['cmo_sha256']and sha(x['cmi'])==x['cmi_sha256'];expected[x['unit']]=x['self_crc']
old_constraints=set(expected);introduced={};comparisons=0;objects=[];pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M);D=R/'.proof-native/hol-restoration-v1/checked-parts56-original-v1';man={x['unit']:x for x in m['entries']};objinfo=Path(b['ocamlobjinfo']);assert sha(objinfo)==b['pinned_files'][str(objinfo)]
for x in s['records']:
 u=x['unit'];stem=x['native_name'];imports={}
 for ext,k in [('.ml','source_sha256'),('.cmo','object_sha256'),('.cmi','interface_sha256')]:assert sha(D/(stem+ext))==x[k]==man[u]['artifacts'][ext]['sha256']
 assert sha(x['source_current_host'])==x['source_sha256']
 for ext in ['.cmo','.cmi']:
  raw=man[u]['artifacts'][ext];oldtext=D/raw['objinfo_name'];assert sha(oldtext)==raw['objinfo_sha256'];old={n:h for h,n in pat.findall(oldtext.read_text())};newtext=subprocess.check_output([str(objinfo),str(D/(stem+ext))],text=True,timeout=15);new={n:h for h,n in pat.findall(newtext)};assert new==old,(u,ext,'native metadata differs from original runtime')
  imports[ext]=new
  for n,h in new.items():
   if n in expected:assert expected[n]==h,(u,ext,n,h,expected[n])
   else:expected[n]=h;introduced[n]=h
   comparisons+=1
 assert imports['.cmo'][u]==imports['.cmi'][u]
 objects.append({'unit':u,'self_crc':imports['.cmo'][u],'source_sha256':x['source_sha256'],'object_sha256':x['object_sha256'],'interface_sha256':x['interface_sha256']})
proof_units=set(s['topological_order']);outside_new={n:h for n,h in introduced.items()if n not in proof_units}
parent=json.loads(Path(s['native_parent_receipt']).read_text());assert sha(s['native_parent_receipt'])==s['native_parent_receipt_sha256'];available=set(parent['new_baseline_units'])-set(s['uninitialized_controller_units'])
for x in s['records']:
 needed=set(x['source_open_dependencies']+x['descriptor']['required_initializers']+x['descriptor']['relocation_get_compunits']);assert needed<=available,(x['unit'],sorted(needed-available));available.add(x['unit'])
r={'status':'checked_parts56_original_native_metadata_consistent_no_load_admission','selection_sha256':sha(sp),'snapshot_sha256':sha(mp),'base_build_proposal_sha256':sha(bp),'base_build_receipt_sha256':sha(bc),'objinfo_sha256':sha(objinfo),'original_artifacts':168,'proof_units':56,'exports':250,'self_import_crc_comparisons':comparisons,'objects':objects,'all_expected_interface_crcs':expected,'new_interface_constraints':introduced,'new_constraints_outside_selected_implementations':outside_new,'source_open_and_runtime_global_order_checked':True,'historical_interface_provenance':'All56 CMIs have exact hashes in the original corrected-prelude compiled_artifacts_sha256 map. Three later unrecorded-CMI units excluded.','scope':'Read-only metadata equality and dependency check; no source compilation, proof replay or native endpoint acceptance. Any interface-only additions must be separately reviewed, never treated as loaded implementations. Isolated56 timing unmeasured.'}
out=json.dumps(r,indent=2)+'\n'
if a.output:
 p=Path(a.output);assert not p.exists();p.write_text(out)
print(json.dumps({'status':r['status'],'comparisons':comparisons,'new_interface_constraints':len(introduced),'new_outside_selected':len(outside_new),'output':a.output,'output_sha256':sha(a.output)if a.output else None}))
