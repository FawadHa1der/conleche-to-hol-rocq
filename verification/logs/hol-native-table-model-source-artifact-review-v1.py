"""Read-only source/provider/ABI review for one fresh table-model unit.
No compiler, preprocessor, theorem initializer, FIFO or parent mutation."""
from pathlib import Path
import argparse,ast,hashlib,importlib.util,json,re,subprocess,sys
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs';H=R/'port/hol-light'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def load(p):return json.loads(Path(p).read_text())
def readcmd(cmd,timeout=120):return subprocess.check_output(cmd,text=True,timeout=timeout)
ap=argparse.ArgumentParser();ap.add_argument('--output');ap.add_argument('--skip-live-parent-readback',action='store_true');a=ap.parse_args()
P=L/'hol-native-table-model-source-build-proposal-v1.json';assert sha(P)=='1879f7668d22eecede98a6c3225645229f4c2c99cc0b85da529e2df05d92b7e7';p=load(P)
for f,h in p['pinned_files'].items():assert sha(f)==h,('changed pin',f)
B=Path(p['build_directory']);assert B.is_dir()
old=load(L/'hol-native-fresh-table-inputs-build-proposal-v2.json');expectedbuilder=Path(old['builder']).read_text().replace('Review-gated two fresh table-input source compiles only.','Review-gated one preserved fresh table-model source compile only.').replace('hol-native-fresh-table-inputs-build-proposal-v2.json',P.name).replace('native_fresh_table_inputs_sources_built_not_executed','native_table_model_source_built_not_executed')
assert Path(p['builder']).read_text()==expectedbuilder and sha(p['builder'])==p['builder_sha256']=='3fa9d0bc383da2844d48e44f434a09cde851963530e4a811b883aea96dbb8698'
func=lambda s:{x.name:ast.dump(x,include_attributes=False)for x in ast.parse(s).body if isinstance(x,ast.FunctionDef)}
assert func(expectedbuilder)==func(Path(old['builder']).read_text())
assert p['limits']==old['limits']==dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
assert p['compile_environment']==old['compile_environment']and p['preprocessor']==old['preprocessor']
plan=load(p['source_plan']);assert sha(p['source_plan'])==p['source_plan_sha256']=='d647ae28c5e46f3ae15ceb6f058cf03d236c07647d2a9c924e2396f4d07fc5a0'
base=load(plan['accepted_parent_receipt']);assert sha(plan['accepted_parent_receipt'])==plan['accepted_parent_receipt_sha256']=='2570e9c9b30e9c4f100504758f45327d30db04b8ffb44c0d7d8546091bfc231e'
assert sha(plan['root_endpoint'])==plan['root_endpoint_sha256'];root=load(plan['root_endpoint']);assert root['proof_receipt_sha256']==sha(plan['accepted_parent_receipt'])and root['new_parent_identity']==base['new_parent_identity']==plan['actual_parent']==p['parent_identity']and root['baseline_units']==len(base['new_baseline_units'])==434 and plan['root_save']=='d2dada71'
wp=load(L/'hol-native-fresh-table-inputs-proof-proposal-v1.json');forbidden=wp['new_parent_uninitialized_globals_for_future_admission'];assert forbidden==plan['forbidden_initialized_globals']==p['forbidden_required_initialized_globals']and len(forbidden)==13
available=set(base['new_baseline_units'])-set(forbidden);assert set(plan['available_initialized_globals'])==available and plan['missing_original_provider_units']==[]
assert len(p['new_sources'])==1;item=p['new_sources'][0];assert item['unit']==plan['unit']=='Source_projection_table_model'and item['unit']not in available and item['unit']not in p['expected_interface_crcs']
assert item['source']==plan['source']and sha(item['source'])==item['source_sha256']==plan['source_sha256']=='73f9e37aeaca332b59653a57165e8630d14e38fc981b04bec87a47348b50ea68'
s=Path(item['source']).read_text();assert s==Path(plan['original_source']).read_text();assert sha(plan['archived_source_packet'])==plan['archived_source_packet_sha256']and load(plan['archived_source_packet'])['source_pins'][plan['archive_pin_key']]==sha(item['source'])
opens=re.findall(r'^open (\w+);;',s,re.M);assert opens==plan['source_opens']==item['source_open_dependencies']==['Con_leche','Graded_kernel','Source_table_graded_transfer']and set(opens)<=available
cmd=list(old['new_sources'][0]['command']);i=cmd.index('-open');cmd[i:i]=['-I',str(B)];cmd[cmd.index('-c')+1]=str(B/'source_projection_table_model.ml');cmd[cmd.index('-o')+1]=str(B/'source_projection_table_model.cmo');assert item['command']==cmd and '-cmi-file'not in cmd and item['fresh_inferred_interface']and item['uses_reviewed_original_camlp5']and set(item['available_globals'])==available
assert [cmd[i+1]for i,x in enumerate(cmd)if x=='-open']==plan['command_opens']==['Hol_fast','Con_leche']
dirs=[Path(cmd[i+1])for i,x in enumerate(cmd)if x=='-I'];assert all(not(d/'source_projection_table_model.cmi').exists()for d in dirs if d!=B)
# Exact original statements, two genuine local premise accesses, and exported
# closure guards. This is source review, not a claim that HOL tactics have run.
statements={n:t for n,t in re.findall(r'let (SOURCE_[A-Z0-9_]+) = prove\s*\(\s*`([^`]+)`',s)};assert statements==plan['statements']and len(statements)==3
for n,t in statements.items():assert hashlib.sha256(t.encode()).hexdigest()==plan['statement_sha256'][n]
assert re.findall(r'ASSUME `([^`]+)`',s)==['EnvModel_pred S env cval','GradedEnvModel S env cval']
for row,name in zip(plan['context_audit'],['SOURCE_ENV_MODEL_TABLE_GROWTH','SOURCE_GRADED_MODEL_TABLE_GROWTH']):assert row['term']in statements[name].split('==>')[-2]
assert 'hyp th<>[] || frees(concl th)<>[]'in s
scrub=re.sub(r'\(\*.*?\*\)|`[^`]*`|"(?:\\.|[^"\\])*"',' ',s,flags=re.S);assert not re.search(r'\b(?:new_axiom|new_definition|new_type_definition)\b',scrub)
assert not any(x in '\n'.join(statements.values())for x in ['source_core','source_pureKnot','source_fueledRun','anyFuel','source_callsSound','source_containerHistoryState'])
refs=set(re.findall(r'\bSOURCE_[A-Z0-9_]+\b',scrub))-set(statements);assert refs=={'SOURCE_INTERP_SAME_CONSTANTS','SOURCE_LITERAL_SAME_CONSTANTS','SOURCE_TABLE_FIND_SAME_CONSTANTS','SOURCE_GRADED_TABLE_GROWTH'}
sourcebindings={x:'Source_table_graded_transfer'for x in sorted(refs)};sourcebindings.update(WellDenoted='Con_leche',ENVMODEL_PRED='Con_leche',expr_INDUCT='Con_leche',GradedEnvModel='Graded_kernel')
for name,unit in sourcebindings.items():assert re.search(r'^let '+name+r'\b',(H/(unit[0].lower()+unit[1:]+'.ml')).read_text(),re.M),(name,unit)
assert plan['fresh_export_names']==list(statements)
for f,h in plan['consumer_sources'].items():assert sha(f)==h and p['pinned_files'][f]==h
assert 'MATCH_MP_TAC SOURCE_GRADED_MODEL_TABLE_GROWTH'in(H/'source_projection_table_history.ml').read_text()
assert 'SOURCE_BLOCK_TABLES_HISTORY_INSTALLED'in(H/'source_anyfuel_projection_available_block_history_direct.ml').read_text()
# Provider artifact/receipt binding is derived from the actual successful
# native restoration, rather than from a unit-name or wrong ancestor receipt.
pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M);crc_count=0;provider_rows=[]
sp=importlib.util.spec_from_file_location('reader',p['object_reader']);reader=importlib.util.module_from_spec(sp);sp.loader.exec_module(reader)
assert {x['unit']for x in plan['direct_initialized_providers']}==set(opens)
for row in plan['direct_initialized_providers']:
 unit=row['unit'];proposal=load(row['accepted_proposal']);receipt=load(row['accepted_receipt']);review=load(row['root_review'])
 for k in ['accepted_proposal','accepted_receipt','root_review']:assert sha(row[k])==row[k+'_sha256']and p['pinned_files'][row[k]]==row[k+'_sha256']
 assert sha(row['accepted_proposal'])==receipt['proposal_sha256']==review['proposal_sha256']and sha(row['accepted_receipt'])==review['checkpoint_sha256']
 assert receipt['child_actual_exit_verified']and receipt['new_parent_retained']and receipt['guard_stop']is None and receipt['exception']is None and receipt['cleanup']==[]and unit in receipt['new_baseline_units']and len(receipt['new_baseline_units'])==review['baseline_units']==row['accepted_baseline_units']
 triple=row['source_and_artifacts'];assert triple['cmo']['path']in proposal['load_objects']
 for ext,x in triple.items():assert sha(x['path'])==x['sha256']==proposal['pinned_files'][x['path']]==p['pinned_files'][x['path']]
 assert sha(H/(unit[0].lower()+unit[1:]+'.ml'))==triple['ml']['sha256']
 selected=next(d/(unit.lower()+'.cmi')for d in dirs if(d/(unit.lower()+'.cmi')).exists());assert selected==Path(triple['cmi']['path'])
 raw=Path(triple['cmo']['path']).read_bytes();desc=reader.unit(reader.Decoder(raw[int.from_bytes(raw[12:16],'big'):]).decode());assert desc['name']==unit and set(desc['required_initializers']+desc['relocation_get_compunits'])<=available
 for kind in ['cmo','cmi']:
  text=readcmd([p['ocamlobjinfo'],triple[kind]['path']],15);imps={n:h for h,n in pat.findall(text)};assert imps[unit]==row['self_crc']==p['expected_interface_crcs'][unit]
  for n,h in imps.items():assert p['expected_interface_crcs'][n]==h,(unit,n);crc_count+=1
 provider_rows.append(dict(unit=unit,accepted_baseline_units=row['accepted_baseline_units'],accepted_receipt_sha256=row['accepted_receipt_sha256'],self_crc=row['self_crc'],selected_cmi=str(selected),triple=triple))
expected=dict(load(L/'hol-native-fresh-table-inputs-controls-build-proposal-v2.json')['expected_interface_crcs'])
for row in load(L/'hol-native-fresh-table-inputs-controls-build-attempt1-checkpoint.json')['new_source_outputs']:expected[row['unit']]=row['self_crc']
assert p['expected_interface_crcs']==expected
endpoint=parents=None
if not a.skip_live_parent_readback:
 endpoint=json.loads(readcmd([sys.executable,str(L/'hol-native-fresh-table-inputs-endpoint-review-v1.py'),'--checkpoint',plan['accepted_parent_receipt'],'--checkpoint-sha256',plan['accepted_parent_receipt_sha256']],240));assert endpoint==load(L/'hol-native-fresh-table-inputs-endpoint-review-v1.json')
 parents=json.loads(readcmd([sys.executable,str(L/'hol-native-fresh-table-inputs-retained-parents-review-v1.py')]));assert parents==load(L/'hol-native-fresh-table-inputs-retained-parents-review-v1.json')
assert B.is_dir()
result=dict(status='one_fresh_table_model_source_constraints_rechecked_after_compile',proposal_sha256=sha(P),reviewer_sha256=sha(__file__),builder_sha256=sha(p['builder']),pins=len(p['pinned_files']),source_units=1,prospective_theorem_exports=3,missing_original_provider_units=0,source_sha256=sha(item['source']),exact_statement_sha256=plan['statement_sha256'],actual_source_bindings=sourcebindings,local_assumption_contexts=plan['context_audit'],provider_records=provider_rows,provider_crc_comparisons=crc_count,old_parent=p['parent_identity'],baseline_units=434,old_endpoint=endpoint,all61_retained_parents=parents,live_readback_skipped=a.skip_live_parent_readback,compiler_monitor_ast_unchanged=True,limits=p['limits'],no_new_fuel_or_semantic_callback_premise=True,future_output_interface_not_yet_created=True,no_historical_fresh_interface_identity_claimed=True,no_compile_preprocessor_proof_fifo_or_parent_action=True,scope=p['scope'],remaining=plan['remaining'])
out=json.dumps(result,indent=2)+'\n'
if a.output:q=Path(a.output);assert not q.exists();q.write_text(out)
print(out,end='')
