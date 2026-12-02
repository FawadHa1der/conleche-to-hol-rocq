"""Read-only check of unbound next32 control templates; does not instantiate or execute them."""
from pathlib import Path
import json,hashlib,argparse
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs';sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
P=L/'hol-native-static-next32-conditional-controls-v1.json';assert sha(P)=='56a805ff8808580fbaeabb3b18dbe20204d9c4478ff8d84ab187a8a2c2602923';p=json.loads(P.read_text())
for f,h in p['pinned_files'].items():assert sha(f)==h
sel=json.loads(Path(p['selection']).read_text());assert sha(p['selection'])==p['selection_sha256'];plan=json.loads((L/'hol-native-static32-control-plan-v1.json').read_text());tokens=p['unbound_tokens']
for key in ['actual_predecessor_identity','actual_predecessor_receipt','actual_predecessor_root_review','actual_predecessor_saved_commit','build_proposal','builder','warm_proposal','warm_runner']:assert p[key]is None
for stem in ['admission','server']:
 s=(L/f'hol-native-static32-{stem}-v1.ml').read_text().replace(plan['nonce'],tokens['nonce']).replace(plan['request_directory'],tokens['request_directory']).replace(plan['new_session_directory'],tokens['new_session_directory']).replace('STATIC32','STATIC NEXT32')
 if stem=='admission':s=s.replace('ppid <> 48610','ppid <> '+tokens['parent_pid'])
 assert (L/f'hol-native-static-next32-{stem}-v1.ml.in').read_text()==s
old=(L/'hol-native-static32-export-audit-v1.ml').read_text();prefix=old.split('let native_static32_exports =')[0];footer=old[old.index('let () =\n  let exports = native_static32_exports'):].replace('native_static32','native_static_next32').replace('STATIC32','STATIC NEXT32').replace('137','134')
assert all(r['export_array']for r in sel['records']);arrays='let native_static_next32_exports = List.concat [\n'+''.join('  List.map (fun (name,th) -> ("'+r['unit']+'." ^ name,th)) '+r['unit']+'.'+r['export_array']+';\n'for r in sel['records'])+' ]\n';assert (L/'hol-native-static-next32-export-audit-v1.ml').read_text()==prefix+arrays+footer
assert 'if hyp th <> [] || frees (concl th) <> [] then failwith'in footer
assert p['expected_exports']==[r['unit']+'.'+e for r in sel['records']for e in r['exports']]and len(p['expected_exports'])==len(set(p['expected_exports']))==134
assert p['original_log_markers']==[m for r in sel['records']for m in r['original_markers']]and len(p['original_log_markers'])==134
assert p['expected_predecessor_baseline_units']==324 and p['future_baseline_units']==359 and p['future_objects']==35
assert p['build_limits']==dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
assert p['warm_limits']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
result=dict(status='next32_source_templates_and_unbound_plan_verified_no_execution',proposal_sha256=sha(P),reviewer_sha256=sha(__file__),exact_pins=len(p['pinned_files']),original_units=32,exports=134,templates=2,auditor_source=1,actual_predecessor_identity=None,all_executable_bindings_unset=True,source_statement_and_semantic_premises_unchanged=True,no_compiler_proof_fifo_or_parent_action=True)
ap=argparse.ArgumentParser();ap.add_argument('--output');a=ap.parse_args();s=json.dumps(result,indent=2)+'\n'
if a.output:
 q=Path(a.output);assert not q.exists();q.write_text(s)
print(s,end='')
