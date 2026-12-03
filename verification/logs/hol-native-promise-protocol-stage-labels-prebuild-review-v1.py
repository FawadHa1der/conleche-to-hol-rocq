"""Read-only diagnostic source compile proposal review. No compiler, initializer,
FIFO, signal, container action or parent mutation. Live identity readback optional.
"""
from pathlib import Path
import argparse,ast,hashlib,json,re,subprocess,sys,tempfile,difflib
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def load(p):return json.loads(Path(p).read_text())
def ref(v):assert sha(v['path'])==v['sha256'];return Path(v['path'])
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);ap.add_argument('--live-readback',action='store_true');args=ap.parse_args();out=Path(args.output);assert not out.exists()
P=L/'hol-native-promise-protocol-build-proposal-v6.json';assert sha(P)=='2ecaf647015a9c28ac9165fea0b0f343471ebf1c68c8d0f86d3fa42a2ffd3246';q=load(P)
basep=ref(q['base_proposal']);assert basep==L/'hol-native-promise-protocol-build-proposal-v4.json'and sha(basep)=='22a02e254ace124de52c0b51c85f4a707e82504f43227991a12c1682ed6f907d';base=load(basep)
oldp=ref(q['previous_source_compile_proposal']);assert sha(oldp)=='ee9ca81005dfeeb32d044f442c34d68f89257566e11cd2742f4ef1bfe7096faf';old=load(oldp)
limits=dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456);assert base['limits']==old['limits']==q['limits']==limits
pins=dict(base['pinned_files'])
for p,h in q['additional_pins'].items():
 if p in pins:assert pins[p]==h
 pins[p]=h
for p,h in old['additional_pins'].items():assert pins[p]==h
for p,h in pins.items():assert sha(p)==h,('changed input',p)
assert q['builder_sha256']==sha(q['builder'])=='1325fcc6b0a58e41ef5cc82d2921375c62e5cb7f69241922b701bf8ee1349780'
assert ref(q['builder_template'])==Path(old['builder'])and sha(old['builder'])=='70ec7027dfa65b893b79d2c0c99dd6bf4c7ccec03edde7fbdb71eae62cccc5ac'
s=Path(q['builder']).read_text();prior=Path(old['builder']).read_text();ast.parse(s)
expected=prior.replace(oldp.name,P.name).replace('Exact reviewed two-failure suffix','Exact reviewed three-failure suffix').replace('conleche-promise-token-spacing-compile-boundary-','conleche-promise-stage-labels-compile-boundary-').replace("len(boundary['complete_failed_request_chain'])==2","len(boundary['complete_failed_request_chain'])==3")
assert s==expected
assert ref(q['builder_delta']).read_text()==''.join(difflib.unified_diff(prior.splitlines(True),s.splitlines(True),fromfile=old['builder'],tofile=q['builder']))
assert s[s.index('initial=preflight()'):]==prior[prior.index('initial=preflight()'):]
assert "if path in d['pinned_files']:assert d['pinned_files'][path]==h"in s
assert "item['command']=[arg.replace(old_directory,q['build_directory'])for arg in item['command']]"in s
assert not q['resource_limits_changed']and not q['automatic_retry_authorized']and not q['semantic_equivalence_or_kernel_acceptance_claimed']
assert q['future_interface_crc_unknown_until_compile']and q['literal_statement_bytes_preserved']and q['all21_literal_statements_definitions_and_tactic_bodies_unchanged']
RP=ref(q['source_repair_plan']);assert sha(RP)=='5f4ca1d5fae666d9fc64ed9979c4088af5948c10b592904ccb1fbf148ee7a148';repair=load(RP)
assert q['source']==repair['new_source']and sha(q['source']['path'])==q['source']['sha256']=='06a185640753f778f718743b2a89962156c0d2565b5ab0341b4b82e5e38823e0'
assert repair['original_source']==old['source']and sha(repair['original_source']['path'])=='4e2ae20c810dce5429757d54d87d05e82af440ce3220c4f3b7361286f918d11d'
original=ref(repair['original_source']).read_text();current=ref(q['source']).read_text();expected=original
names=re.findall(r'(?m)^let (SOURCE_\w+) = prove',original);assert len(names)==len(repair['insertions'])==21
for name,item in zip(names,repair['insertions']):
 marker='let () = Printf.printf "[SOURCE PROMISE STAGE] '+name+'\\n%!";;\n'
 assert item==dict(theorem=name,inserted_text=marker)and original.count('let '+name+' = prove')==1
 expected=expected.replace('let '+name+' = prove',marker+'let '+name+' = prove',1)
assert current==expected
stripped=current
for item in repair['insertions']:stripped=stripped.replace(item['inserted_text'],'',1)
assert stripped==original
assert ref(repair['exact_diff']).read_text()==''.join(difflib.unified_diff(original.splitlines(True),current.splitlines(True),fromfile=repair['original_source']['path'],tofile=q['source']['path']))
pat=re.compile(r'(?m)^let (SOURCE_\w+) = prove\s*\(\s*`([^`]*)`');oldterms=list(pat.finditer(original));newterms=list(pat.finditer(current));assert len(oldterms)==len(newterms)==21
for ot,nt in zip(oldterms,newterms):
 assert ot.group(1,2)==nt.group(1,2)
 assert original[ot.end():original.find(';;',ot.end())+2]==current[nt.end():current.find(';;',nt.end())+2]
assert re.findall(r'^open (\w+);;',current,re.M)==['Con_leche','Source_table_records']
assert not re.search(r'\b(new_axiom|mk_thm|CHEAT_TAC|Obj\.magic)\b',current)
assert len(base['new_sources'])==1;item=base['new_sources'][0];command=[arg.replace(base['build_directory'],q['build_directory'])for arg in item['command']]
assert command.count('-c')==command.count('-o')==command.count('-pp')==1 and '-cmi-file'not in command
assert command[-3]==str(Path(q['build_directory'])/'source_actual_promise_protocol.ml')and command[-1]==str(Path(q['build_directory'])/'source_actual_promise_protocol.cmo')
assert item['unit']=='Source_actual_promise_protocol'and item['compiled_name']=='source_actual_promise_protocol.ml'
bc=q['current_boundary'];assert bc['selected_parent_identity']==base['parent_identity']and base['parent_identity']['pid']==3731 and bc['selected_baseline_units']==429
assert bc['native_live_count']==14 and bc['linux_terminal_historical_count']==48
assert sha(ref(bc['reviewer']))=='eac9f7f676e08bd25950bac9b7caab3823792c24a129b598e014afe87c665fad'
assert sha(ref(bc['expected_report']))=='1d43233e220a14f1785d5a9e900a670542bccdd7caa5954cb346caf03586f9e1'
# Resolve the actual first-found direct/quotation CMIs under the unchanged command.
dirs=[Path(command[i+1])for i,v in enumerate(command)if v=='-I'];selected=[];comparisons=0
crcpat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M)
for unit in ['Hol_fast','Con_leche','Source_table_records']:
 path=next(d/(unit.lower()+'.cmi')for d in dirs if(d/(unit.lower()+'.cmi')).exists());assert sha(path)==pins[str(path)]
 info=subprocess.check_output([base['ocamlobjinfo'],str(path)],text=True,timeout=15);imports={n:h for h,n in crcpat.findall(info)}
 assert imports[unit]==base['expected_interface_crcs'][unit]
 for name,h in imports.items():assert base['expected_interface_crcs'][name]==h;comparisons+=1
 selected.append(dict(unit=unit,path=str(path),sha256=sha(path),self_crc=imports[unit],import_count=len(imports)))
receipt=load(ref(q['preserved_spacing_source_compile']));assert receipt['status']=='native_promise_protocol_source_built_not_executed'
for p,h in receipt['artifacts'].items():assert sha(p)==h
assert ref(q['preserved_failed_attempt3'])==ref(repair['original_failed_attempt'])
assert 'Admission/server need fresh nonce and request/session paths' in q['controls_reuse_policy']
parents=None
if args.live_readback:
 td=Path(tempfile.mkdtemp(prefix='conleche-stage-labels-prebuild-'));po=td/'current14.json'
 r=subprocess.run([sys.executable,bc['reviewer']['path'],'--output',str(po)],capture_output=True,text=True,timeout=120)
 assert r.returncode==0,(r.stdout,r.stderr);assert sha(po)==bc['expected_report']['sha256'];parents=load(po)
 assert parents['native_count']==14 and len(parents['complete_failed_request_chain'])==3
assert not Path(q['build_directory']).exists()
result=dict(status='stage_labelled_one_source_prebuild_review_passed_no_compile',reviewer_sha256=sha(__file__),proposal_sha256=sha(P),base_proposal_sha256=sha(basep),builder_sha256=sha(q['builder']),source_sha256=q['source']['sha256'],pins=len(pins),additional_pins=len(q['additional_pins']),selected_first_found_interfaces=selected,selected_interface_crc_comparisons=comparisons,exact21_anonymous_print_insertions_only=True,removing_insertions_recovers_original_bytes=True,all21_literal_statements_and_tactic_bodies_identical=True,all_semantic_definitions_unchanged=True,no_kernel_acceptance_claim=True,monitor_command_environment_preprocessor_abi_and_reap_unchanged=True,limits=limits,current_boundary=parents,live_readback_skipped=not args.live_readback,actual_compile_command=command,all_failed_attempts_and_original_sources_preserved=True,new_interface_or_object_crc_not_yet_known=True,auditor_reuse_conditional_on_actual_crc=True,fresh_admission_server_control_nonce_and_paths_required=True,no_compile_proof_fifo_parent_signal_or_container_action=True)
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(status=result['status'],output=str(out),sha256=sha(out)),indent=2))
