"""Read-only current-ABI exact source-build review; no compile, preprocessor or proof."""
from pathlib import Path
import argparse,ast,hashlib,importlib.util,json,re,shlex,subprocess
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs';D=R/'.proof-native/hol-restoration-v1/checked-parts3-source-inputs-v1'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
ap=argparse.ArgumentParser();ap.add_argument('--output');args=ap.parse_args()
P=L/'hol-native-checked-parts3-source-build-proposal-v1.json';assert sha(P)=='8060ddeb77e075a44a16e2dde7fc6a7332606d90185ad97d09110f0db8dbecae';p=json.loads(P.read_text())
for f,h in p['pinned_files'].items():assert sha(f)==h,('pin',f)
assert sha(p['builder'])==p['builder_sha256']=='8414c0fa3d9adacce1a07326910f57eb578a1bcce9cef163d7b99ed3b08ff4b2'
oldp=json.loads((L/'hol-native-checked-parts56-build-proposal-v1.json').read_text());old=Path(oldp['builder']).read_text();s=old.replace('Review-gated three small admission/auditor/server source compiles only. No proof, link, FIFO request or session launch.','Review-gated three exact theorem-source compiles only. Original grammar preprocessing is allowed; no theorem initializer, kernel, link, FIFO or session launch.').replace('hol-native-checked-parts56-build-proposal-v1.json','hol-native-checked-parts3-source-build-proposal-v1.json').replace('native_checked_parts56_controls_built_not_executed','native_checked_parts3_sources_compiled_not_executed')
x="    target=B/item['compiled_name'];target.write_bytes(Path(item['source']).read_bytes());assert sha(target)==item['source_sha256']";s=s.replace(x,x+"\n    current_cmi=Path(item['retained_interface']);assert sha(current_cmi)==item['retained_interface_sha256']\n    copied_cmi=target.with_suffix('.cmi');copied_cmi.write_bytes(current_cmi.read_bytes());assert sha(copied_cmi)==item['retained_interface_sha256']")
x="        selfcrc=imports[item['unit']];assert miimports[item['unit']]==selfcrc";s=s.replace(x,x+"\n        assert selfcrc==item['expected_self_crc'] and sha(cmi)==item['retained_interface_sha256']")
x="        assert needed<=set(item['available_globals']),(item['unit'],sorted(needed-set(item['available_globals'])))";s=s.replace(x,x+"\n        assert needed==set(item['expected_required_globals']),(item['unit'],'compiled provider bindings differ from sealed source object',sorted(needed),item['expected_required_globals'])")
s=s.replace("            imports=imports,descriptor=desc))","            imports=imports,descriptor=desc,retained_interface_input=item['retained_interface'],\n            historical_interface_byte_hash_recorded=False,interface_output_provenance=item['interface_output_provenance']))")
s=s.replace("    linux_parents_untouched=True,commands=[],new_source_outputs=[])","    linux_parents_untouched=True,theorem_initializers_not_executed=True,\n    current_abi_interfaces_not_claimed_historical=True,commands=[],new_source_outputs=[])")
assert Path(p['builder']).read_text()==s
old_functions={x.name:ast.dump(x,include_attributes=False)for x in ast.parse(old).body if isinstance(x,ast.FunctionDef)};new_functions={x.name:ast.dump(x,include_attributes=False)for x in ast.parse(s).body if isinstance(x,ast.FunctionDef)};assert old_functions==new_functions
assert p['limits']==oldp['limits']==dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
assert p['compile_environment']==oldp['compile_environment']and p['preprocessor']==oldp['preprocessor'];assert p['forbidden_required_initialized_globals']==oldp['forbidden_required_initialized_globals']
planpath=Path(p['original_source_plan']);assert sha(planpath)==p['original_source_plan_sha256'];plan=json.loads(planpath.read_text());bindingpath=Path(p['source_binding_plan']);assert sha(bindingpath)==p['source_binding_plan_sha256'];bindings=json.loads(bindingpath.read_text());snapshotpath=Path(p['source_snapshot']);assert sha(snapshotpath)==p['source_snapshot_sha256'];snap=json.loads(snapshotpath.read_text());obs=json.loads((L/'hol-native-checked-parts-three-interface-observation-v1.json').read_text());ob={x['unit']:x for x in obs['records']};sn={x['unit']:x for x in snap['records']}
expected=dict(oldp['expected_interface_crcs']);assert p['additional_interface_constraints']==plan['additional_interface_constraints_not_in_selected56_map']and len(p['additional_interface_constraints'])==617
for n,h in p['additional_interface_constraints'].items():assert n not in expected;expected[n]=h
assert expected==p['expected_interface_crcs']
readerpath=Path(p['object_reader']);spec=importlib.util.spec_from_file_location('reader',readerpath);reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader);pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M);count=0;rows=[];basecmd=oldp['new_sources'][0]['command'];B=Path(p['build_directory']);available=set(json.loads((L/'hol-native-table21-warm-attempt1-checkpoint.json').read_text())['new_baseline_units'])-set(p['forbidden_required_initialized_globals']);available.update(json.loads((L/'hol-native-checked-parts56-selection-v1.json').read_text())['topological_order'])
assert len(p['new_sources'])==len(plan['records'])==len(bindings['units'])==3
for item,r,binding in zip(p['new_sources'],plan['records'],bindings['units']):
 u=item['unit'];assert u==r['unit']==binding['unit'];stem=u[0].lower()+u[1:];src=Path(item['source']);cmi=Path(item['retained_interface']);oldobj=Path(item['old_object_evidence']);assert src==D/'sources'/(stem+'.ml')and cmi==D/'retained-interfaces'/(stem+'.cmi')and oldobj==D/'sealed-object-evidence'/(stem+'.cmo')
 for kind,path,key in [('source',src,'source_sha256'),('interface',cmi,'retained_interface_sha256'),('object',oldobj,'old_object_evidence_sha256')]:assert sha(path)==item[key]==sn[u]['artifacts'][kind]['sha256']==ob[u]['artifacts'][kind]['sha256']
 assert sha(r['exact_source'])==sha(src)==r['source_sha256'];rp=Path(r['original_source_and_object_receipt']);assert sha(rp)==r['original_source_and_object_receipt_sha256']==item['original_source_and_object_receipt_sha256'];receipt=json.loads(rp.read_text());assert int(receipt['exit_code'])==0;assert receipt['runtime_source_sha256']['hol-light/'+stem+'.ml']==sha(src)and receipt['runtime_object_sha256'][u+'.cmo']==sha(oldobj)
 assert item['historical_interface_byte_hash_recorded']is False and r['historical_interface_byte_hash_recorded']is False and ob[u]['historical_interface_hash_recorded']is False
 imports={}
 for kind,path in [('object',oldobj),('interface',cmi)]:
  text=subprocess.check_output([p['ocamlobjinfo'],str(path)],text=True,timeout=15);imps={n:h for h,n in pat.findall(text)};assert imps==ob[u]['artifacts'][kind]['imports']
  for n,h in imps.items():assert expected[n]==h,(u,kind,n);count+=1
  imports[kind]=imps
 assert imports['object'][u]==imports['interface'][u]==item['expected_self_crc']
 raw=oldobj.read_bytes();off=int.from_bytes(raw[12:16],'big');desc=reader.unit(reader.Decoder(raw[off:]).decode());needed=set(desc['required_initializers']+desc['relocation_get_compunits']);assert sorted(needed)==item['expected_required_globals'] and needed<=available;assert set(item['available_globals'])==available
 providers=['Hol_fast']+sorted(set(r['sealed_cmo_required_initializers']+r['source_open_dependencies'])-{'Hol_fast','Stdlib','Stdlib__List','Stdlib__Printf'});assert providers==binding['explicit_compiler_opens']and set(providers)<=available
 names={}
 for x in binding['providers']:
  assert sha(x['source'])==x['source_sha256']and sha(x['interface'])==x['interface_sha256']
  for n in re.findall(r'^let\s+(?:rec\s+)?([A-Za-z_][A-Za-z0-9_\']*)',Path(x['source']).read_text(),re.M):names.setdefault(n,set()).add(x['unit'])
 collisions={n:sorted(v)for n,v in names.items()if len(v)>1};assert collisions==binding['top_level_lexical_shadowing_scan_collisions']and set(collisions)=={'is_some','isDigit'};assert all(not re.search(r'\b'+re.escape(n)+r'\b',src.read_text())for n in collisions)
 cmd=list(basecmd[:basecmd.index('-c')]);cmd[1:1]=['-cmi-file',str(cmi)];cmd+=['-I',str(D/'retained-interfaces'),'-I',str(B)]
 for provider in providers:cmd+=['-open',provider]
 cmd+=['-pp',shlex.join(p['preprocessor']['command']),'-c',str(B/(stem+'.ml')),'-o',str(B/(stem+'.cmo'))];assert cmd==item['command']
 assert str(D/'sealed-object-evidence')not in cmd and str(oldobj)not in cmd
 assert item['expected_exports']==r['exports']and item['export_array']==r['export_array'];available.add(u);rows.append(dict(unit=u,source_sha256=sha(src),current_interface_sha256=sha(cmi),self_crc=item['expected_self_crc'],historical_interface_byte_hash_recorded=False,explicit_provider_opens=providers,required_globals=item['expected_required_globals'],future_exports=item['expected_exports']))
assert sum(len(r['future_exports'])for r in rows)==8
result={'status':'three_source_current_interface_build_metadata_verified_no_execution','proposal_sha256':sha(P),'reviewer_sha256':sha(__file__),'pins':len(p['pinned_files']),'sources':3,'future_exports':8,'source_and_current_interface_and_old_object_artifacts':9,'native_and_original_self_import_crc_comparisons':count,'additional_interface_constraints':617,'all_monitor_function_asts_equal_reviewed56_builder':True,'complete_builder_delta_verified':True,'full_signature_inclusion_flag':True,'original_source_bytes_unchanged':True,'old_object_evidence_never_passed_to_compiler':True,'records':rows,'limits':p['limits'],'limitations':'No historical CMI-byte identity is claimed. Explicit provider opens are a newly frozen source-build environment, corroborated by original source opens and sealed object required globals; actual new object bindings remain untested until compilation. Prospective availability assumes a separately accepted56 prefix and earlier fresh3 units, not current parent initialized state. Compiler success would not prove any theorem; separate kernel replay/direct hyp+frees/three-axiom audit remains required. All617 interface constraints are signatures only, not loaded implementation premises.','no_compiler_preprocessor_kernel_queue_or_parent_action':True}
s=json.dumps(result,indent=2)+'\n'
if args.output:
 out=Path(args.output);assert not out.exists();out.write_text(s)
print(s,end='')
