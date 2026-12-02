"""Read-only exact v1→v2 control-build delta/resource/current-preservation review.
This checks source metadata only; it never invokes a compiler, linker, proof or FIFO.
The historical v1 reviewer is run in static-only mode, then the separately root-reviewed
13-native/48-terminal checker is run in full; original all61 liveness is not reissued.
"""
from pathlib import Path
import argparse,ast,copy,hashlib,json,subprocess,sys,tempfile,difflib
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
STEM='table-model';EXPECTED_PROPOSAL='b410b9a3b682a7cbf78f0e06b0ddf84d0207d31e2a7a484941d8cde15128d46c'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def load(p):return json.loads(Path(p).read_text())
def pinned(e):assert sha(e['path'])==e['sha256'];return Path(e['path'])
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);a=ap.parse_args();out=Path(a.output);assert not out.exists()
P=L/f'hol-native-{STEM}-controls-build-proposal-v2.json';assert sha(P)==EXPECTED_PROPOSAL;p=load(P)
D=p['derivation'];O=pinned(D['original_proposal']);old=load(O);OB=pinned(D['original_builder']);OR=pinned(D['original_readonly_reviewer'])
for f,h in old['pinned_files'].items():assert p['pinned_files'][f]==h
for f,h in p['pinned_files'].items():assert sha(f)==h,('changed pin',f)
B=Path(p['builder']);assert sha(B)==p['builder_sha256']
# Every old semantic/compiler/interface input is unchanged. Only an explicit allowlist differs.
allowed={'status','builder','builder_sha256','pinned_files','build_directory','limits','new_sources','delta','scope','future_gate','all61_retained','all61_parents_retained','all60_parents_retained'}
for k,v in old.items():
 if k not in allowed:assert p[k]==v,('unapproved old field delta',k)
assert set(p)-set(old)=={'historical_retention_flags_not_current_liveness','active_preservation','resource_review','derivation'}
assert p['historical_retention_flags_not_current_liveness']=={k:old[k]for k in old if k in ['all61_retained','all61_parents_retained','all60_parents_retained']}
assert not any(k in p for k in ['all61_retained','all61_parents_retained','all60_parents_retained'])
assert p['limits']==dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=3145728)
expected_limits=dict(old['limits']);expected_limits['prelaunch_free_kib']=3145728;assert p['limits']==expected_limits
assert p['build_directory']==old['build_directory'].removesuffix('-v1')+'-v2'
assert len(p['new_sources'])==3
for n,o in zip(p['new_sources'],old['new_sources']):
 expected=copy.deepcopy(o);expected['command']=[v.replace(old['build_directory'],p['build_directory'])for v in o['command']];assert n==expected
 assert sha(n['source'])==n['source_sha256'] and '-pp'not in n['command'] and '-cmi-file'not in n['command'] and not n['uses_reviewed_original_camlp5']
 assert n['command'][0].endswith('/ocamlc') and '-c'in n['command'] and len(n['command'])==len(o['command'])
assert D['guard_difference']=={'prelaunch_free_kib':[6291456,3145728]}
# Whole-file exact reconstruction: no hidden monitor, environment, CRC, timeout or cleanup delta.
block="""# Explicit revised preservation gate: original61 is historical, not a current liveness claim.
# This read-only checker authenticates exact13 native identities and preserves48 terminal records.
preservation=d['active_preservation']
preservation_dir=Path(tempfile.mkdtemp(prefix=preservation['observation_prefix']))
preservation_output=preservation_dir/'readback.json'
preservation_run=subprocess.run([sys.executable,preservation['reviewer'],'--output',str(preservation_output)],
    stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=240)
(preservation_dir/'stdoutstderr.log').write_text(preservation_run.stdout)
print('PRESERVATION READBACK '+json.dumps(dict(exit_code=preservation_run.returncode,
    report=str(preservation_output),log=str(preservation_dir/'stdoutstderr.log'))),flush=True)
assert preservation_run.returncode==0,preservation_run.stdout
assert sha(preservation_output)==preservation['expected_report_sha256']
preservation_readback=json.loads(preservation_output.read_text())
assert preservation_readback['native_count']==13 and preservation_readback['linux_terminal_count']==48
assert preservation_readback['linux_live_count_claimed']==0
assert any(x['identity']==d['parent_identity'] and x['baseline_units']==preservation['selected_baseline_units']
           for x in preservation_readback['native_parents'])
"""
s=OB.read_text();assert s.count('6291456')==5
s=s.replace('subprocess,time,traceback','subprocess,time,traceback,sys,tempfile').replace(O.name,P.name).replace('6291456','3145728')
marker="for p,h in d['pinned_files'].items():assert sha(p)==h,('changed input',p)\n";assert s.count(marker)==2;s=s.replace(marker,marker+'\n'+block,1)
marker="    linux_parents_untouched=True,commands=[],new_source_outputs=[])";assert s.count(marker)==1
s=s.replace(marker,"    linux_parents_untouched=True,commands=[],new_source_outputs=[],\n    preservation_readback=str(preservation_output),preservation_readback_sha256=sha(preservation_output),\n    native_live_retained=13,linux_terminal_historical=48,linux_liveness_or_restoration_claim=False)")
assert B.read_text()==s
func=lambda text:{x.name:ast.dump(x,include_attributes=False)for x in ast.parse(text).body if isinstance(x,ast.FunctionDef)}
assert func(B.read_text())==func(OB.read_text().replace('6291456','3145728'))
for name in ['host','group','interrupt','expired','info','descriptor']:assert func(B.read_text())[name]==func(OB.read_text())[name]
assert B.read_text().index('preservation_run=subprocess.run')<B.read_text().index('initial=preflight()')<B.read_text().index("B=Path(d['build_directory'])")
assert "fresh=preflight(prelaunch)"in B.read_text() and "h['free_kib']<2097152"in B.read_text() and "h['free_percent']<20"in B.read_text()
diff=''.join(difflib.unified_diff(OB.read_text().splitlines(True),B.read_text().splitlines(True),fromfile=str(OB),tofile=str(B)));assert (L/f'hol-native-{STEM}-controls-v2-builder.diff').read_text()==diff
# Recompute the original measured evidence, retaining original6GiB admission and actual exits.
E=Path(p['resource_review']['evidence']);assert sha(E)==p['resource_review']['evidence_sha256'];e=load(E)
assert e['old_prelaunch_free_kib']==6291456 and e['proposed_prelaunch_free_kib']==3145728
assert e['unchanged']=={k:v for k,v in p['limits'].items()if k!='prelaunch_free_kib'}
assert p['limits']['prelaunch_free_kib']==p['limits']['group_rss_kib']+p['limits']['host_free_kib']
for f,h in e['evidence_files'].items():assert sha(f)==h
metrics=[]
for batch in e['sampled_control_evidence']:
 C=pinned(batch['checkpoint']);c=load(C);CP=pinned(batch['proposal']);cp=load(CP);assert c['proposal_sha256']==sha(CP)
 assert len(batch['commands'])==len(c['commands'])==len(cp['new_sources'])==3
 for f,h in c['artifacts'].items():assert sha(f)==h
 for r,actual,n in zip(batch['commands'],c['commands'],cp['new_sources']):
  assert r=={k:actual[k]for k in r} and actual['command']==n['command'] and '-pp'not in actual['command']
  assert actual['passed']and actual['exit_code']==0 and actual['remaining_group']==actual['cleanup']==[] and actual['guard_stop']is None and actual['exception']is None
  assert actual['deadline_seconds']==30 and actual['group_rss_cap_kib']==1048576 and actual['prelaunch_free_floor_kib']==6291456
  assert actual['minimum_free_kib']>=2097152 and actual['minimum_free_percent']>=20
  assert sha(actual['log'])==actual['log_sha256'];metrics.append(actual)
assert e['maximum_sampled_group_rss_kib']==max(c['peak_group_rss_kib']for c in metrics)==4976
assert e['maximum_sampled_command_seconds']==max(c['seconds']for c in metrics)==0.209
assert e['minimum_sampled_command_seconds']==min(c['seconds']for c in metrics)==0.199
assert len(e['limitations'])==4 and len(metrics)==6
# The original complete ABI/artifact/source auditor is reused without a current61-live claim.
# Its static mode is followed by the exact approved replacement live-preservation gate below.
T=Path(tempfile.mkdtemp(prefix=f'conleche-{STEM}-controls-v2-static-'))
origout=T/'original-static-review.json'
OR=L/'hol-native-table-model-controls-prior-artifact-endpoint-v1.py';assert sha(OR)=='214fa55ee5ba5593fe1ba3e70db4c59caf539a50352deea96208e9f1a85d17dd'
args=[sys.executable,str(OR),'--output',str(origout)]
if STEM=='table-model':args.append('--skip-live-parent-readback')
r=subprocess.run(args,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=300)
(T/'original-static-stdoutstderr.log').write_text(r.stdout);assert r.returncode==0,r.stdout
orig=load(origout);assert orig['live_readback_skipped'] and orig['proposal_sha256']==sha(O)
if STEM=='table-model':assert orig['pins']==3251 and orig['actual_output_crc_comparisons']==1666 and orig['all61_retained_parents']is None
else:assert orig['pinned_files']==3213 and orig['source_cmo_cmi_crc_comparisons']==598 and orig['all61_retained']is None
pres=p['active_preservation'];PR=Path(pres['reviewer']);PP=Path(pres['plan']);assert sha(PR)==pres['reviewer_sha256']and sha(PP)==pres['plan_sha256'];plan=load(PP)
assert sha(pres['expected_report'])==pres['expected_report_sha256']==sha(pres['root_independent_report'])==pres['root_independent_report_sha256']
assert sha(pres['incident'])==pres['incident_sha256']==plan['incident_sha256'] and sha(pres['historical_archive'])==pres['historical_archive_sha256']==plan['historical_archive_sha256']
assert pres['native_live_count']==13 and pres['linux_terminal_historical_count']==48 and pres['original61_is_historical_only']
assert pres['root_baseline_approval_received']and pres['not_a_control_build_grant']
assert pres['selected_baseline_units']==(434 if STEM=='table-model' else 429)
CPR=L/'hol-native-parent-preservation-after-promise-failure-review-v1.py';assert sha(CPR)=='3840860da889266e7c12d345cd9ad7fc424e580d7fdde3fbe262d85e44082431'
current=T/'current-preservation.json';r=subprocess.run([sys.executable,str(CPR),'--output',str(current)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=240)
(T/'preservation-stdoutstderr.log').write_text(r.stdout);assert r.returncode==0,r.stdout
assert sha(current)=='b0016da22853439b9eddb578b75db2600afc639987d3552d789d3078ab57877e';live=load(current)
assert live['native_count']==13 and live['linux_terminal_count']==48 and live['linux_live_count_claimed']==0 and live['native_second_identity_idle_scan_passed']
assert any(v['identity']==p['parent_identity']and v['baseline_units']==pres['selected_baseline_units']for v in live['native_parents'])
# Historical guard reference is unchanged; this proposal changes no proof runner.
assert live['compile_guards']['prelaunch_free_kib']==6291456 and live['proof_guard_reference']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
cp=load(p['control_plan'])
assert Path(p['build_directory']).is_dir()
assert not Path(old['build_directory']).exists()
# Actual table request/session presence is verified by the separate endpoint verifier.
result=dict(status='control_build_inputs_current_failed_boundary_rechecked_not_theorem_execution',proposal_sha256=sha(P),builder_sha256=sha(B),reviewer_sha256=sha(__file__),original_proposal_sha256=sha(O),original_builder_sha256=sha(OB),original_static_review_sha256=sha(origout),pinned_files=len(p['pinned_files']),all_original_pins_preserved=True,source_control_bytes_identical=True,commands_only_isolated_output_path_delta=True,builder_entire_diff_verified=True,all_function_ast_identical_after_only_prelaunch_constant_normalization=True,live_monitor_cap_floor_percent_deadline_cleanup_unchanged=True,old_limits=old['limits'],proposed_limits=p['limits'],resource_evidence_sha256=sha(E),sampled_commands=6,maximum_sampled_peak_kib=4976,measured_seconds_range=[0.199,0.209],sampling_is_not_a_hard_memory_guarantee=True,active_preservation_report_sha256=sha(current),incident_sha256=pres['incident_sha256'],native_exact_live_idle_count=13,terminal_historical_linux_count=48,original61_liveness_not_reissued=True,selected_parent=p['parent_identity'],selected_baseline_units=pres['selected_baseline_units'],proof_admission6gib_unchanged=True,root_resource_code_review_and_explicit_slot_grant_still_required=True,no_compiler_initializer_link_fifo_signal_or_parent_mutation=True)
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(status=result['status'],output=str(out),sha256=sha(out)),indent=2))
