"""Read-only retrospective fresh table-input compilation artifact constraints. No compiler,
preprocessor, theorem initializer, FIFO or parent mutation is performed."""
from pathlib import Path
import argparse,ast,hashlib,json,re,shlex,subprocess
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs';H=R/'port/hol-light'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def load(p):return json.loads(Path(p).read_text())
ap=argparse.ArgumentParser();ap.add_argument('--output');ap.add_argument('--skip-live-parent-readback',action='store_true');a=ap.parse_args()
P=L/'hol-native-fresh-table-inputs-build-proposal-v2.json';assert sha(P)=='8b45ee0763118d5b10d7cdf98b450868f9d814497497d12819a7df0c84386753';p=load(P)
for f,h in p['pinned_files'].items():assert sha(f)==h,('changed pin',f)
B=Path(p['build_directory']);assert B.is_dir()
old=load(L/'hol-native-static-fourth32-build-proposal-v1.json');oldtext=Path(old['builder']).read_text();expected=oldtext.replace('Review-gated three small admission/auditor/server source compiles only.','Review-gated two fresh table-input source compiles only.').replace('hol-native-static-fourth32-build-proposal-v1.json',P.name).replace('native_static_fourth32_controls_built_not_executed','native_fresh_table_inputs_sources_built_not_executed')
assert Path(p['builder']).read_text()==expected and sha(p['builder'])==p['builder_sha256']=='90434133333a243cac3ee7aae665b988eda2681f35f802617a0c72cd65718770'
assert ast.dump(ast.parse(expected),include_attributes=False)==ast.dump(ast.parse(Path(p['builder']).read_text()),include_attributes=False)
assert p['limits']==old['limits']==dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
assert p['compile_environment']==old['compile_environment']and p['preprocessor']==old['preprocessor']
plan=load(p['source_plan']);assert sha(p['source_plan'])==p['source_plan_sha256']=='a5c600bb87a6432bc82e0d14b209fcca6d536ec1dc31a167b8788e4834cd6b24'
c=load(L/'hol-native-static-fourth32-warm-attempt1-checkpoint.json');root=load(L/'hol-native-static-fourth32-root-endpoint-review.json');assert root['new_parent_identity']==c['new_parent_identity']==p['parent_identity']==plan['actual_parent'];assert c['new_parent_identity']['pid']==3731 and len(c['new_baseline_units'])==429
warm=load(L/'hol-native-static-fourth32-warm-proposal-v2.json');forbidden=set(warm['new_parent_uninitialized_globals_for_future_admission']);assert forbidden==set(p['forbidden_required_initialized_globals'])and len(forbidden)==12
available=set(c['new_baseline_units'])-forbidden;assert plan['missing_original_providers']==[]
basecmd=old['new_sources'][0]['command'];basecmd=basecmd[:basecmd.index('-c')]+['-I',str(B),'-open','Hol_fast','-open','Con_leche','-pp',shlex.join(p['preprocessor']['command'])]
assert len(p['new_sources'])==2;rows=[];providers={x['unit']:x for x in plan['direct_initialized_providers']};assert set(providers)=={'Con_leche','Source_projection_install','Source_table_records','Source_table_field_laws','Source_table_scope','Source_inference'}
for provider in providers.values():
 assert provider['unit']in available
 for k,v in provider.items():
  if k in ['artifact_review','accepted_proposal','accepted_receipt','accepted_foundation_receipt','root_review']:assert str(v)in p['pinned_files'] and sha(v)==p['pinned_files'][str(v)]
 for f,h in provider.get('triples',{}).items():assert sha(f)==h and p['pinned_files'][f]==h
original_names=['source_context_exact','source_projection_accepted_table_entries_exact']
for i,(item,srow,name)in enumerate(zip(p['new_sources'],plan['new_sources'],original_names)):
 unit=name[0].upper()+name[1:];assert item['unit']==srow['unit']==unit and item['compiled_name']==name+'.ml'
 source=Path(item['source']);assert source.read_bytes()==Path(srow['original_source']).read_bytes()and sha(source)==item['source_sha256']==srow['source_sha256'];assert unit not in available and unit not in p['expected_interface_crcs']
 text=source.read_text();opens=re.findall(r'^open (\w+);;',text,re.M);assert opens==item['source_open_dependencies']==srow['source_open_dependencies']and set(opens)<=available
 cmd=list(basecmd)
 if i:idx=cmd.index('-pp');cmd[idx:idx]=['-open','Source_inference']
 cmd+=['-c',str(B/(name+'.ml')),'-o',str(B/(name+'.cmo'))];assert cmd==item['command']and '-cmi-file'not in cmd
 assert item['fresh_inferred_interface']and item['uses_reviewed_original_camlp5'];assert set(item['available_globals'])==available
 dirs=[Path(cmd[j+1])for j,x in enumerate(cmd)if x=='-I'];assert all(not(d/(name+'.cmi')).exists()for d in dirs if d!=B),('fresh unit already has interface',unit)
 rows.append(dict(unit=unit,source_sha256=sha(source),source_open_dependencies=opens,command_open_dependencies=['Hol_fast','Con_leche']+(['Source_inference']if i else []),fresh_interface=True));available.add(unit)
# Explicit uppercase theorem identifiers in the preserved target must resolve
# through its actual source/command opens; OCaml opens do not re-export opens.
target=Path(p['new_sources'][1]['source']).read_text();scrub=re.sub(r'\(\*.*?\*\)|`[^`]*`|"(?:\\.|[^"\\])*"',' ',target,flags=re.S)
names=set(re.findall(r'\bSOURCE_[A-Z0-9_]+\b',scrub)) - {'SOURCE_ACCEPTED_TABLE_ENTRY_INPUTS_EXACT'}
provider_theorems={};referenced={}
for mod in ['Source_projection_install','Source_table_records','Source_table_field_laws','Source_table_scope','Source_inference']:
 text=(H/(mod[0].lower()+mod[1:]+'.ml')).read_text()
 for n in re.findall(r'^let (SOURCE_\w+)\b',text,re.M):provider_theorems.setdefault(n,[]).append(mod)
for n in sorted(names):assert len(provider_theorems.get(n,[]))==1,(n,provider_theorems.get(n));referenced[n]=provider_theorems[n][0]
assert [n for n,u in referenced.items()if u=='Source_inference']==['SOURCE_PE_BODY','SOURCE_PE_FIELDSORT','SOURCE_PE_LEVELPARAMS','SOURCE_PE_NUMPARAMS','SOURCE_PE_STRUCTSORT']
assert 'hyp th<>[] || frees(concl th)<>[]'in target and not re.search(r'\bnew_axiom\b|\bASSUME\s*`',target)
# Compare selected interface imports to the recorded original ABI, including
# the actual first file visible on the exact compiler -I search order.
cmd=p['new_sources'][1]['command'];dirs=[Path(cmd[j+1])for j,x in enumerate(cmd)if x=='-I'];pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M);crcs=0;interface_rows=[]
for unit in sorted(set(providers)|{'Hol_fast'}):
 candidates=[d/(unit.lower()+'.cmi')for d in dirs if (d/(unit.lower()+'.cmi')).exists()];assert candidates,unit
 path=candidates[0];assert str(path)in p['pinned_files']and sha(path)==p['pinned_files'][str(path)]
 text=subprocess.check_output([p['ocamlobjinfo'],str(path)],text=True,timeout=15);imports={n:h for h,n in pat.findall(text)};assert unit in imports
 for n,h in imports.items():assert p['expected_interface_crcs'][n]==h,(unit,n);crcs+=1
 interface_rows.append(dict(unit=unit,selected_interface=str(path),sha256=sha(path),self_crc=imports[unit],imports=len(imports)))
parents=None;endpoint=None
if not a.skip_live_parent_readback:
 q=L/'hol-native-static-fourth32-endpoint-review-v1.py';r=subprocess.run(['python3',str(q),'--checkpoint',str(L/'hol-native-static-fourth32-warm-attempt1-checkpoint.json'),'--checkpoint-sha256','b9667be87b2fc69c9add99c25fc9d99431543abb82c26df36bd27118b76fc2a9'],capture_output=True,text=True,check=True,timeout=240);endpoint=json.loads(r.stdout);assert endpoint==load(L/'hol-native-static-fourth32-endpoint-review-v1.json')
 q=L/'hol-native-static-fourth32-retained-parents-review-v1.py';r=subprocess.run(['python3',str(q)],capture_output=True,text=True,check=True,timeout=120);parents=json.loads(r.stdout);assert parents==load(L/'hol-native-static-fourth32-retained-parents-review-v1.json')
assert B.is_dir()
result=dict(status='fresh_table_inputs_build_source_constraints_rechecked_retrospectively',proposal_sha256=sha(P),reviewer_sha256=sha(__file__),pins=len(p['pinned_files']),fresh_source_units=rows,original_provider_restorations=0,expected_fresh_theorem_exports=1,explicit_source_theorem_provider_bindings=referenced,selected_interfaces=interface_rows,interface_crc_comparisons=crcs,exact_parent=p['parent_identity'],baseline=429,forbidden_uninitialized_globals=sorted(forbidden),all60_retained=parents,old_endpoint=endpoint,live_readback_skipped=a.skip_live_parent_readback,limits=p['limits'],builder_monitor_ast_unchanged=True,first_fresh_replay_held_pending_actual_build_and_separate_controls_review=True,no_compiler_preprocessor_proof_fifo_or_parent_mutation=True,limitations='Source/provider constraints and interface ABI are metadata checks. Actual output validation is performed by the separate controls prebuild reviewer. No theorem proof or historical fresh interface identity is claimed.')
s=json.dumps(result,indent=2)+'\n'
if a.output:q=Path(a.output);assert not q.exists();q.write_text(s)
print(s,end='')
