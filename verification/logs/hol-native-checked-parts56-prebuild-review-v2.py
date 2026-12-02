"""Read-only exact56 prerequisite/control metadata review; never builds or loads."""
from pathlib import Path
import argparse,ast,hashlib,json,re,subprocess,importlib.util
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs';I=R/'.proof-native/hol-restoration-v1/checked-parts56-original-v1'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
ap=argparse.ArgumentParser();ap.add_argument('--output');a=ap.parse_args()
P=L/'hol-native-checked-parts56-build-proposal-v1.json';assert sha(P)=='3f4282c38d3ec52750b2e8acdf13ab2d465964de3ceb8a391dc4b5ac257b651f';p=json.loads(P.read_text())
for f,h in p['pinned_files'].items():assert sha(f)==h,('input',f)
assert sha(p['builder'])==p['builder_sha256']=='c55b50966132daaa9c9ed654c098f0602649432c67fbbc86eba8424d3abf0033'
assert p['limits']==dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
oldp=json.loads((L/'hol-native-table21-build-proposal-v1.json').read_text());oldbuilder=Path(oldp['builder']).read_text();expected=oldbuilder.replace('hol-native-table21-build-proposal-v1.json','hol-native-checked-parts56-build-proposal-v1.json').replace('native_table21_controls_built_not_executed','native_checked_parts56_controls_built_not_executed');assert Path(p['builder']).read_text()==expected
assert p['compile_environment']==oldp['compile_environment']and p['limits']==oldp['limits']
plan=json.loads((L/'hol-native-checked-parts56-control-plan-v1.json').read_text());oldplan=json.loads((L/'hol-native-table21-control-plan-v1.json').read_text());sel=json.loads(Path(p['original_selection']).read_text());assert sha(p['original_selection'])==p['original_selection_sha256'];baseline=(L/'hol-native-table21-baseline-v1.txt').read_text().splitlines();assert len(baseline)==223 and p['parent_identity']==plan['old_parent_identity']==sel['native_parent_identity'] and p['parent_identity']['pid']==87910
for stem in ['admission','server']:
 source=(L/f'hol-native-table21-{stem}-v1.ml').read_text().replace(oldplan['nonce'],plan['nonce']).replace(oldplan['request_directory'],plan['request_directory']).replace(oldplan['new_session_directory'],plan['new_session_directory']).replace('TABLE21','CHECKED PARTS56')
 if stem=='admission':source=source.replace('ppid <> 77581','ppid <> 87910')
 assert (L/f'hol-native-checked-parts56-{stem}-v1.ml').read_text()==source
olda=(L/'hol-native-table21-export-audit-v1.ml').read_text();prefix=olda.split('let native_table21_exports =')[0];footer=olda[olda.index('let () =\n  let exports = native_table21_exports'):].replace('table21','checked_parts56').replace('TABLE21','CHECKED PARTS56').replace('122','250')
array='let native_checked_parts56_exports = List.concat [\n'+''.join('  List.map (fun (name,th) -> ("'+e['unit']+'." ^ name,th)) '+e['unit']+'.'+e['export_array']+';\n'for e in sel['records'])+' ]\n';assert (L/'hol-native-checked-parts56-export-audit-v1.ml').read_text()==prefix+array+footer
assert 'if hyp th <> [] || frees (concl th) <> [] then failwith'in footer
assert len(p['new_sources'])==3
for new,old in zip(p['new_sources'],oldp['new_sources']):
 cmd=list(new['command']);i=cmd.index('-c');assert cmd[i-2:i]==['-I',str(I)];cmd[i-2:i]=[];cmd=[v.replace(p['build_directory'],oldp['build_directory']).replace('native_checked_parts56_','native_table21_')for v in cmd];assert cmd==old['command']and '-pp'not in cmd
 assert sha(new['source'])==new['source_sha256']
readerpath=Path(p['object_reader']);spec=importlib.util.spec_from_file_location('reader',readerpath);reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
expected=dict(p['expected_interface_crcs']);forbidden=set(p['forbidden_required_initialized_globals']);available=set(baseline)-forbidden;assert p['forbidden_required_initialized_globals']==oldplan['future_uninitialized_globals']and len(forbidden)==6;pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M);counts=0;report=[]
for row in sel['records']:
 u=row['unit'];stem=row['native_name'];source=Path(row['source_current_host']);assert sha(source)==row['source_sha256'];rp=Path(row['original_receipt']);assert sha(rp)==row['original_receipt_sha256']=='c6675d2d368e677c0e2bf3a9700fb8576f5661e3ec35e0d7750694537eb866fe';r=json.loads(rp.read_text());trip={'.ml':row['source_sha256'],'.cmo':row['object_sha256'],'.cmi':row['interface_sha256']};assert int(r['exit_code'])==0
 for ext,h in trip.items():assert r['compiled_artifacts_sha256'][stem+ext]==h and sha(I/(stem+ext))==h
 assert r['build_snapshots_sha256'][stem+'.ml']==trip['.ml'];lp=Path(row['original_log']);assert sha(lp)==row['original_log_sha256']==r['kernel_log_sha256'];log=lp.read_text();s=source.read_text();m=re.search(r'let\s+'+re.escape(row['export_array'])+r'\s*=\s*\[(.*?)\];;',s,re.S);assert m;pair=re.findall(r'"([A-Z][A-Z0-9_]*)"\s*,\s*([A-Z][A-Z0-9_]*)',m.group(1));assert [x for x,y in pair]==row['exports']and all(x==y for x,y in pair)
 assert row['export_array']+';;'in s[m.end():]and 'List.iter'in s[m.end():]
 for marker in row['original_markers']:assert log.count(marker)==1
 raw=(I/(stem+'.cmo')).read_bytes();off=int.from_bytes(raw[12:16],'big');desc=reader.unit(reader.Decoder(raw[off:]).decode());assert desc==row['descriptor'];required=set(desc['required_initializers']+desc['relocation_get_compunits']+row['source_open_dependencies']);assert required<=available and not(required&forbidden),(u,sorted(required-available));available.add(u)
 imps={}
 for ext in ['cmo','cmi']:
  text=subprocess.check_output([p['ocamlobjinfo'],str(I/(stem+'.'+ext))],text=True,timeout=15);imps[ext]={name:h for h,name in pat.findall(text)}
  for name,h in imps[ext].items():assert expected[name]==h,(u,ext,name);counts+=1
 assert imps['cmo'][u]==imps['cmi'][u];report.append({'unit':u,'original_provenance_basis':'corrected-prelude exact compiled triple + source snapshot + original VERIFIED export markers','triple':trip,'self_crc':imps['cmo'][u],'exports':row['exports']})
assert len(report)==56 and sum(len(x['exports'])for x in report)==250
assert all(set(x['available_globals'])==available for x in p['new_sources'])
assert not set(sel['excluded_later_units'])&{x['unit']for x in report}
assert len(available|forbidden)==279 and plan['new_baseline_units']==282
endpoint=L/'hol-native-table21-endpoint-review-v1.py';assert sha(endpoint)=='e429cd613eda6bb919439de0e2ab642517e1659e6fdff9e898a6247f44c7ea16';r=subprocess.run([json.loads((L/'hol-native-table21-warm-proposal-v1.json').read_text())['python'],str(endpoint)],check=True,capture_output=True,text=True,timeout=120);e=json.loads(r.stdout);assert e['idle']['new_parent']==p['parent_identity']and e['baseline_units']==223
result={'status':'checked_parts56_exact_prebuild_metadata_recheck_passed_no_compile_or_proof','proposal_sha256':sha(P),'reviewer_sha256':sha(__file__),'pins':len(p['pinned_files']),'original_artifacts':168,'units':56,'exports':250,'self_import_crc_comparisons':counts,'records':report,'new_auditor_checks_hypotheses_and_frees':True,'builder_functions_and_runtime_guards_exact_to_accepted_table21':True,'exact_old_parent':e['idle']['new_parent'],'six_native_parents_idle_via_accepted_table21_endpoint':True,'no_compiler_proof_queue_or_parent_action':True,'limits':p['limits'],'excluded_later_units':sel['excluded_later_units'],'scope':'Build-only metadata. Isolated56 runtime unmeasured; future59-object/282-unit proof replay needs separate review/release. Three later unrecorded-CMI units excluded. Fresh available-history entry/table and full graph/fold remain open.'}
s=json.dumps(result,indent=2)+'\n'
if a.output:
 out=Path(a.output);assert not out.exists();out.write_text(s)
print(s,end='')
