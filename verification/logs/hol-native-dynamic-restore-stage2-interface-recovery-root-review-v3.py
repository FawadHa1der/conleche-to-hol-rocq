from pathlib import Path
import ast, datetime, fcntl, hashlib, json, re
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight');L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  fcntl.fcntl(f.fileno(),48,1)
  for b in iter(lambda:f.read(65536),b''):h.update(b)
 return h.hexdigest()
def read(n,h):
 p=L/n;assert sha(p)==h;return json.loads(p.read_text())
a=read('hol-native-dynamic-restore-stage2-build-proposal-v2.json','4ae5b80820c4304cab16c0b84996a3a2e43faade0d8b9baa69e385bfdb93e6a5')
b=read('hol-native-dynamic-restore-stage2-build-proposal-v3.json','2ed7f29449b25cf8628366e19a9b21c17f466d7f754004b1c73fa80a1eba5b9f')
m=read('hol-native-dynamic-restore-stage2-interface-recovery-v3.json','f0e318ceb59d99b04f9c7c879f03197751b1c34893cf10425f79c669591b4214')
c=read('hol-native-dynamic-restore-stage2-interface-recovery-actual-v3.json','e6b70c6824a30158a262cd2e46eb8c9c92a59c6e85e21bcbaf241b7ccd7168f4')
base=read('hol-native-base774-feasibility-v1.json','dcc72fa0eab8fa7729fec89445d05416e90ccf4268fe0b417e062e205e1f243c')
for p,h in b['pinned_files'].items():assert sha(p)==h, p
for p in c['manifest'],c['helper']:assert sha(p['path'])==p['sha256']
assert c['count']==len(c['files'])==193 and c['exception'] is None
assert c['container_state_before']==c['container_state_after']
assert c['container_state_after']['Status']=='exited' and c['container_state_after']['Pid']==0
rows={x['unit']:x for x in base['rows']};records={x['unit']:x for x in c['files']};imports={}
for filename in ['objinfo_139_source_inference_frame_atoms_cmo.log','objinfo_140_source_inference_frame_atoms_cmi.log']:
 raw=(R/'.proof-native/hol-restoration-v1/dynamic-restore-stage2-build-v2'/filename).read_text()
 imports[filename]={n:h for h,n in re.findall(r'^\s+([0-9a-f]{32})\s+(\w+)\s*$',raw,re.M)}
assert len(next(iter(imports.values())))==534 and len(set(tuple(sorted(x.items()))for x in imports.values()))==1
selectedold={x['unit']for x in a['selected_interfaces']};cohort={x['unit']for x in a['new_sources']}
missing=set(next(iter(imports.values())))-selectedold-cohort
assert len(missing)==193 and missing==set(records)
for row in m['exact_original_recovery']['files']:
 n=row['unit'];fresh=records[n];old=rows[n]['artifacts']['cmi'];assert old==row['historical_cmi']
 assert fresh['sha256']==old['sha256']==sha(fresh['path'])==row['expected_original_cmi_sha256']
 assert fresh['historical_path']==old['path'] and fresh['path']==row['proposed_local_cmi']
 assert fresh['historical_expected_self_crc']==row['expected_self_crc']==a['expected_interface_crcs'][n]==next(iter(imports.values()))[n]
 assert sha(row['current_source'])==row['historical_source']['sha256']
assert b['selected_interfaces'][:430]==a['selected_interfaces'] and len(b['selected_interfaces'])==623
assert len({x['unit']for x in b['selected_interfaces']})==len({x['basename']for x in b['selected_interfaces']})==623
for row in b['selected_interfaces'][430:]:
 fresh=records[row['unit']];assert row['source']==fresh['path'] and row['sha256']==fresh['sha256'] and row['expected_crc']==fresh['historical_expected_self_crc']
for key in ['expected_interface_crcs','forbidden_required_initialized_globals','accepted_baseline','compile_environment','limits','proof_limits','object_reader','ocamlobjinfo','export_audit','safe_source_scan']:
 assert a[key]==b[key],key
assert len(a['new_sources'])==len(b['new_sources'])==33
for x,y in zip(a['new_sources'],b['new_sources']):
 assert {k:v for k,v in x.items()if k!='command'}=={k:v for k,v in y.items()if k!='command'}
 assert [s.replace('build-v2','build-v3')for s in x['command']]==y['command']
f=lambda p:{n.name:ast.dump(n,include_attributes=False)for n in ast.walk(ast.parse(Path(p).read_text())) if isinstance(n,ast.FunctionDef)}
assert len(f(a['builder']))==11 and f(a['builder'])==f(b['builder'])
r=b['interface_recovery'];assert r['status'].startswith('UNREADY') and all(r[x] is None for x in ['actual_artifacts','artifact_receipt','independent_review','root_review'])
assert r['expected_original_artifacts']=={x['path']:x['sha256']for x in c['files']}
# The failclosed recovery gate precedes all process/memory access. Exact review pins and original bytes are mandatory.
t=Path(b['builder']).read_text();assert t.index("recovery=d['interface_recovery']")<t.index('def host():')<t.index('initial=preflight()')
result=dict(status='passed_exact193_original_recovery_and_v3_source_root_review_no_build_or_proof',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),reviewer_sha256=sha(__file__),recovery_receipt=dict(path=str(L/'hol-native-dynamic-restore-stage2-interface-recovery-actual-v3.json'),sha256=sha(L/'hol-native-dynamic-restore-stage2-interface-recovery-actual-v3.json')),proposal=dict(path=str(L/'hol-native-dynamic-restore-stage2-build-proposal-v3.json'),sha256=sha(L/'hol-native-dynamic-restore-stage2-build-proposal-v3.json')),all3507_input_pins_rechecked=True,all193_original_cmi_bytes_match_pinned_base774=True,all193_historical_expected_crcs_match_both_actual_sixth_unit_import_tables=True,all193_source_bytes_match_historical_source=True,container_remained_stopped=True,selected_interfaces=623,old430_selections_unchanged=True,all33_sources_commands_opens_and_runtime_admissions_unchanged_except_fresh_directory=True,all11_builder_function_ASTs_unchanged=True,expected_crc_map_and_metadata_validation_unchanged=True,resource_guards_unchanged=True,unready_gate_still_closed_pending_separate_ready_proposal=True,fresh_objinfo_not_run=True,compressed_CMI_payloads_not_independently_decoded=True,no_compiler_proof_fifo_signal_or_parent_action=True,scope='Original signatures only; no additional initializer admission or proof execution. Fresh selected-CMI metadata will still be checked by the guarded build. Recovery makes no claim about unobserved imports of the remaining27 units.',full_port_complete=False)
p=L/'hol-native-dynamic-restore-stage2-interface-recovery-root-review-v3.json';assert not p.exists();p.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(path=str(p),sha256=sha(p),recovered_bytes=c['byte_total'])))
