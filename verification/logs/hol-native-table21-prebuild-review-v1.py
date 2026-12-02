"""Read-only table21 exact metadata/source/object admission review; no build or queue."""
from pathlib import Path
import argparse,hashlib,json,re,ast,subprocess,importlib.util
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs';I=R/'.proof-native/hol-restoration-v1/table21-original-v1'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def parsed(v):return ast.literal_eval(v)if isinstance(v,str)else v
ap=argparse.ArgumentParser();ap.add_argument('--output');a=ap.parse_args()
P=L/'hol-native-table21-build-proposal-v1.json';assert sha(P)=='be06e121cad934848c298b100bc374cb6126d9d4b3e7feaeb0e5d1d2f469120c';p=json.loads(P.read_text())
for f,h in p['pinned_files'].items():assert sha(f)==h,('input',f)
assert sha(p['builder'])==p['builder_sha256']=='1667e34174e28b488b15bd379f5a02946d55b7c57cf5bf0a55bcc9bd61e37a71'
assert p['limits']==dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
oldp=json.loads((L/'hol-native-relational11-build-proposal-v3.json').read_text());oldbuilder=Path(oldp['builder']).read_text();expected=oldbuilder.replace('hol-native-relational11-build-proposal-v3.json','hol-native-table21-build-proposal-v1.json').replace('native_relational11_controls_built_not_executed','native_table21_controls_built_not_executed');assert Path(p['builder']).read_text()==expected
assert p['compile_environment']==oldp['compile_environment'] and p['limits']==oldp['limits']
plan=json.loads((L/'hol-native-table21-control-plan-v1.json').read_text());oldplan=json.loads((L/'hol-native-relational11-control-plan-v1.json').read_text());sel=json.loads((L/'hol-native-table21-selection-v1.json').read_text());baseline=(L/'hol-native-relational11-baseline-v1.txt').read_text().splitlines();assert len(baseline)==199 and p['parent_identity']==plan['old_parent_identity']==sel['native_parent_identity']
for stem in ['admission','server']:
 source=(L/f'hol-native-relational11-{stem}-v1.ml').read_text().replace(oldplan['nonce'],plan['nonce']).replace(oldplan['request_directory'],plan['request_directory']).replace(oldplan['new_session_directory'],plan['new_session_directory']).replace('RELATIONAL11','TABLE21')
 if stem=='admission':source=source.replace('ppid <> 47285','ppid <> 77581')
 assert (L/f'hol-native-table21-{stem}-v1.ml').read_text()==source
olda=(L/'hol-native-relational11-export-audit-v1.ml').read_text();prefix=olda.split('let native_relational11_exports =')[0];footer=olda[olda.index('let () =\n  let exports = native_relational11_exports'):].replace('relational11','table21').replace('RELATIONAL11','TABLE21').replace('22','122').replace('if hyp th <> [] then failwith ("NATIVE TABLE21: open hypotheses " ^ name);','if hyp th <> [] || frees (concl th) <> [] then failwith ("NATIVE TABLE21: nonclosed theorem " ^ name);')
array='let native_table21_exports = List.concat [\n'+''.join('  List.map (fun (name,th) -> ("'+e['unit']+'." ^ name,th)) '+e['unit']+'.'+e['export_array']+';\n'for e in sel['records'])+' ]\n';assert (L/'hol-native-table21-export-audit-v1.ml').read_text()==prefix+array+footer
assert 'if hyp th <> [] || frees (concl th) <> [] then failwith' in footer
for new,old in zip(p['new_sources'],oldp['new_sources']):
 cmd=list(new['command']);i=cmd.index('-c');assert cmd[i-2:i]==['-I',str(I)];cmd[i-2:i]=[];cmd=[v.replace(p['build_directory'],oldp['build_directory']).replace('native_table21_','native_relational11_')for v in cmd];assert cmd==old['command'] and '-pp'not in cmd
 source=Path(new['source']);assert sha(source)==new['source_sha256']
readerpath=Path(p['object_reader']);spec=importlib.util.spec_from_file_location('reader',readerpath);reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
expected=dict(p['expected_interface_crcs']);available=set(baseline)-set(p['forbidden_required_initialized_globals']);assert p['forbidden_required_initialized_globals']==oldplan['future_uninitialized_globals'];pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M);counts=0;report=[]
for row in sel['records']:
 u=row['unit'];stem=row['native_name'];source=Path(row['source_current_host']);assert sha(source)==row['source_sha256'];rp=Path(row['original_receipt']);assert sha(rp)==row['original_receipt_sha256'];r=json.loads(rp.read_text());trip={'.ml':row['source_sha256'],'.cmo':row['object_sha256'],'.cmi':row['interface_sha256']}
 if rp.name=='hol-corrected-foundation-prelude-checkpoint.json':
  original=parsed(r['compiled_artifacts_sha256']);assert int(r['exit_code'])==0
  for ext,h in trip.items():assert original[stem+ext]==h
  assert parsed(r['build_snapshots_sha256'])[stem+'.ml']==trip['.ml'];logsha=r['kernel_log_sha256'];basis='corrected original compiled triple + snapshot'
 elif u=='Source_table_field_laws':
  original=parsed(r['source_object_inputs'])[u];rebuilt=next(x for x in parsed(r['rebuilt'])if x['unit']==u)
  assert original['source_sha256']==trip['.ml']==rebuilt['source_sha256'];assert original['object_sha256']==trip['.cmo']==rebuilt['object_sha256'];assert rebuilt['interface_sha256']==trip['.cmi'];assert rebuilt['old_interface_crc']==rebuilt['new_interface_crc']==row['historical_interface_crc'];assert r['status']=='passed intermediate common HOL cold restoration';logsha=r['log_sha256'];basis='common-resume source_object_inputs + rebuilt retained interface'
 else:
  assert int(r['exit_code'])==0 and r['module_exports'][u]==row['exports'];assert r['source_sha256']['hol-light/'+stem+'.ml']==trip['.ml'];assert r['object_sha256'][u+'.cmo']==trip['.cmo'];assert r['interface_sha256'][u+'.cmi']==trip['.cmi'];logsha=r['kernel_log_sha256'];basis='original table fresh sealed source/object/interface maps'
 lp=Path(row['original_log']);assert sha(lp)==row['original_log_sha256']==logsha;log=lp.read_text()
 s=source.read_text();m=re.search(r'let\s+'+re.escape(row['export_array'])+r'\s*=\s*\[(.*?)\];;',s,re.S);assert m;pair=re.findall(r'"([A-Z][A-Z0-9_]*)"\s*,\s*([A-Z][A-Z0-9_]*)',m.group(1));assert [x for x,y in pair]==row['exports'] and all(x==y for x,y in pair)
 assert row['export_array']+';;' in s[m.end():] and 'List.iter' in s[m.end():]
 for marker in row['original_markers']:assert log.count(marker)==1
 for ext,h in trip.items():assert sha(I/(stem+ext))==h
 raw=(I/(stem+'.cmo')).read_bytes();off=int.from_bytes(raw[12:16],'big');desc=reader.unit(reader.Decoder(raw[off:]).decode());assert desc==row['descriptor']
 required=set(desc['required_initializers']+desc['relocation_get_compunits']+row['source_open_dependencies']+row['historical_compiler_open_dependencies']);assert required<=available,(u,sorted(required-available));available.add(u)
 imps={}
 for ext in ['cmo','cmi']:
  text=subprocess.check_output([p['ocamlobjinfo'],str(I/(stem+'.'+ext))],text=True,timeout=15);imps[ext]={name:h for h,name in pat.findall(text)}
  for name,h in imps[ext].items():assert expected[name]==h,(u,ext,name);counts+=1
 assert imps['cmo'][u]==imps['cmi'][u]
 report.append({'unit':u,'original_provenance_basis':basis,'triple':trip,'self_crc':imps['cmo'][u],'exports':row['exports']})
assert len(report)==21 and sum(len(x['exports'])for x in report)==122
assert all(set(x['available_globals'])==available for x in p['new_sources'])
result={'status':'table21_exact_prebuild_metadata_recheck_passed_no_compile_or_proof','proposal_sha256':sha(P),'reviewer_sha256':sha(__file__),'pins':len(p['pinned_files']),'original_artifacts':63,'units':21,'exports':122,'self_import_crc_comparisons':counts,'records':report,'new_auditor_checks_hypotheses_and_frees':True,'builder_functions_and_runtime_guards_exact_to_accepted_relational11_v3':True,'no_compiler_proof_queue_or_parent_action':True,'limits':p['limits'],'scope':'Build-only metadata. Snapshot is exact; future proof replay and fresh available-entry/table endpoints remain separate review/closure obligations.'}
s=json.dumps(result,indent=2)+'\n'
if a.output:
 out=Path(a.output);assert not out.exists();out.write_text(s)
print(s,end='')
