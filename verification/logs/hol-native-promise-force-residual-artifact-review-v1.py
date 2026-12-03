"""Read-only actual force source/ABI review. Never compiles, loads HOL or reads a FIFO."""
from pathlib import Path
import argparse,hashlib,importlib.util,json,stat,subprocess,sys,tempfile
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 p=Path(p).resolve(strict=True);assert stat.S_ISREG(p.lstat().st_mode)
 return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p):return json.loads(Path(p).read_text())
def ref(e):assert sha(e['path'])==e['sha256'];return Path(e['path'])
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);ap.add_argument('--live-readback',action='store_true');a=ap.parse_args();out=Path(a.output);assert not out.exists()
P=L/'hol-native-promise-force-build-proposal-v2.json';assert sha(P)=='e5143fe8ecd59189a00c07872c7f44340580ca0cf19244af81f60fe50ff3100a';q=load(P);b=load(ref(q['base_proposal']))
assert sha(q['builder'])==q['builder_sha256']=='639562939fef00b066e503a6d720d9823e0c8bd9b438a45a7c99f7dc3f030ae0'
pins=dict(b['pinned_files'])
for p,h in q['additional_pins'].items():
 if p in pins:assert pins[p]==h
 pins[p]=h
for p,h in pins.items():assert sha(p)==h,('changed pin',p)
cp=load(q['future_receipt']) # Actual receipt is authenticated against the reaped wrapper below.
w=load(q['future_wrapper']);assert w['helper_exit_code']==0 and w['helper_reaped']and not w['remaining_helper_group']and w['helper_group_readback_error']is None and w['exception']is None
assert not w['automatic_retry_performed']and not w['acceptance_promotion_performed']
assert w['raw_checkpoint']==str(Path(q['build_directory'])/'build-checkpoint.json')
assert sha(w['raw_checkpoint'])==w['raw_checkpoint_sha256']==w['durable_checkpoint_sha256']==sha(q['future_receipt'])
assert sha(w['stdoutstderr'])==w['stdoutstderr_sha256']
assert cp['status']=='native_promise_force_source_built_not_executed'and cp['proposal_sha256']==sha(P)
assert cp['kernel_or_session_not_executed']and cp['native_live_retained']==15 and cp['linux_terminal_historical']==48
assert sha(cp['failed_boundary_readback'])==cp['failed_boundary_readback_sha256']==q['current_boundary']['expected_report']['sha256']
for p,h in cp['artifacts'].items():assert sha(p)==h
assert len(cp['commands'])==len(cp['new_source_outputs'])==1
c=cp['commands'][0];assert c['command']==q['command']and c['passed']and c['exit_code']==0
assert c['remaining_group']==c['cleanup']==[]and c['guard_stop']is None and c['exception']is None
assert c['prelaunch_free_floor_kib']==6291456 and c['deadline_seconds']==30 and c['group_rss_cap_kib']==1048576
assert c['minimum_free_kib']>=2097152 and c['minimum_free_percent']>=20 and c['seconds']<=30 and c['peak_group_rss_kib']<=1048576
assert sha(c['log'])==c['log_sha256']
o=cp['new_source_outputs'][0];assert o['unit']=='Source_actual_promise_force'and dict(path=o['source'],sha256=o['source_sha256'])==q['source']
assert len(o['self_crc'])==32 # Self/import CRCs are measured and mutually validated below.
proto=load(ref(q['protocol_source_receipt']))['new_source_outputs'][0]
expected=dict(b['expected_interface_crcs']);expected[proto['unit']]=proto['self_crc']
v=L/'hol-native-promise-protocol-call-complete-recipe-validate-v1.py';assert sha(v)=='c64aba94f5917cc000de69aaf00eeaccab59b891473e3efb0f4336d4ed38eede'
sp=importlib.util.spec_from_file_location('accepted_read_only_abi',v);mod=importlib.util.module_from_spec(sp);sp.loader.exec_module(mod)
count,details=mod.objects_validate(b,[o],expected,set(q['forbidden_required_initialized_globals']))
required=o['descriptor']['required_initializers'];assert required==o['descriptor']['relocation_get_compunits']==['Hol_fast','Source_actual_promise_protocol','Stdlib','Stdlib__Format','Stdlib__List','Stdlib__Printf']
assert set(required)<=set(q['available_globals'])and o['unit']not in q['selected_baseline_units']
assert o['imports'][proto['unit']]==proto['self_crc']and len(q['selected_baseline_units'])==433
parents=None
if a.live_readback:
 t=Path(tempfile.mkdtemp(prefix='conleche-force-actual-abi-'));p=t/'parents.json'
 run=subprocess.run([sys.executable,str(ref(q['current_boundary']['reviewer'])),'--output',str(p)],capture_output=True,text=True,timeout=180)
 assert run.returncode==0,(run.stdout,run.stderr)
 assert sha(p)==q['current_boundary']['expected_report']['sha256'];parents=load(p)
 assert parents['native_count']==15 and any(e['identity']==q['selected_parent_identity']and e['baseline_units']==433 for e in parents['native_parents'])
result=dict(status='force_actual_source_and_abi_passed_no_theorem_initializer',reviewer_sha256=sha(__file__),proposal_sha256=sha(P),receipt_sha256=sha(q['future_receipt']),wrapper_sha256=sha(q['future_wrapper']),pins=len(pins),crc_comparisons=count,outputs=details,required_globals=required,all_required_globals_already_initialized=True,selected_parent=q['selected_parent_identity'],baseline_units=433,source_limits=q['limits'],current15=parents,live_readback_skipped=not a.live_readback,closed_force_theorem_claim=False,no_compiler_proof_fifo_signal_or_parent_action=True)
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(status=result['status'],output=str(out),sha256=sha(out)),indent=2))
