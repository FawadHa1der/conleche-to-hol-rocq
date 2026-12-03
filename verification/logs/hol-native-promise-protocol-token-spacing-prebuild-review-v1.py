"""Read-only compact source-compile proposal check. No compile/proof/FIFO action."""
from pathlib import Path
import argparse,ast,hashlib,json,re,subprocess,sys,tempfile,difflib
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def pair(p):return dict(path=str(p),sha256=sha(p))
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);ap.add_argument('--live-readback',action='store_true');a=ap.parse_args();out=Path(a.output);assert not out.exists()
P=L/'hol-native-promise-protocol-build-proposal-v5.json';assert sha(P)=='ee9ca81005dfeeb32d044f442c34d68f89257566e11cd2742f4ef1bfe7096faf';q=json.loads(P.read_text())
basep=Path(q['base_proposal']['path']);assert basep==L/'hol-native-promise-protocol-build-proposal-v4.json'and sha(basep)==q['base_proposal']['sha256']=='22a02e254ace124de52c0b51c85f4a707e82504f43227991a12c1682ed6f907d';base=json.loads(basep.read_text())
limits=dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456);assert base['limits']==q['limits']==limits
pins=dict(base['pinned_files'])
for p,h in q['additional_pins'].items():
 if p in pins:assert pins[p]==h
 pins[p]=h
for p,h in pins.items():assert sha(p)==h,('changed input',p)
assert q['builder_sha256']==sha(q['builder'])=='70ec7027dfa65b893b79d2c0c99dd6bf4c7ccec03edde7fbdb71eae62cccc5ac'
assert sha(base['builder'])=='875b1a275529977b536b158561e7f75c19409ce1f1849eb97446bed240512c1a'
s=Path(q['builder']).read_text();old=Path(base['builder']).read_text();ast.parse(s)
# Frozen exact diff is checked against both full sources. The substantive
# monitor/compile/ABI/cleanup suffix is byte-identical apart from count metadata.
assert sha(q['builder_delta']['path'])==q['builder_delta']['sha256']=='84d23090c77aa7fe71b92f89909e94c5c0ed6119bcdd13ad70c6d7666890fd9e'
assert Path(q['builder_delta']['path']).read_text()==''.join(difflib.unified_diff(old.splitlines(True),s.splitlines(True),fromfile=base['builder'],tofile=q['builder']))
assert s[s.index('def host():'):s.index('# Exact reviewed')]==old[old.index('def host():'):old.index('# Exact reviewed')]
assert s[s.index('initial=preflight()'):]==old[old.index('initial=preflight()'):].replace('native_live_retained=13,','native_live_retained=14,')
# No inherited config other than the explicit source/output and boundary edits
# can enter the new builder. Guards use the inherited map and an exact assertion.
assert "assert len(d['new_sources'])==1 and q['limits']==d['limits']"in s
assert "if path in d['pinned_files']:assert d['pinned_files'][path]==h"in s
assert "item['command']=[arg.replace(old_directory,q['build_directory'])for arg in item['command']]"in s
assert "assert sha(boundary_report)==q['current_boundary']['expected_report']['sha256']"in s
assert "len(boundary['complete_failed_request_chain'])==2 and boundary['no_unreviewed_trailing_log']"in s
assert not q['resource_limits_changed']and not q['automatic_retry_authorized']and not q['semantic_equivalence_or_kernel_acceptance_claimed']
assert q['future_interface_crc_unknown_until_compile']and not q['literal_statement_bytes_preserved']
RP=Path(q['source_repair_plan']['path']);assert sha(RP)==q['source_repair_plan']['sha256']=='374b3e4ec3ad77bed836ae7518554af6e047ae29826421607a860d0b60524bc1';repair=json.loads(RP.read_text())
assert q['source']==repair['new_source']and sha(q['source']['path'])==q['source']['sha256']=='4e2ae20c810dce5429757d54d87d05e82af440ce3220c4f3b7361286f918d11d'
assert repair['original_source']['sha256']==base['new_sources'][0]['source_sha256']=='19c8290c9f45fd90961132985129b642f94ed18c1b16d74274bf9d73f59238c7'
prior=Path(repair['original_source']['path']).read_text();current=Path(q['source']['path']).read_text()
assert prior==repair['original_source_text']and current==repair['new_source_text']and prior.replace('=\\','= \\').replace('.~','. ~')==current
assert prior.count('=\\')==1 and prior.count('.~')==5 and len(current)==len(prior)+6
assert re.sub(r'\s','',prior)==re.sub(r'\s','',current)
pat=re.compile(r'(?m)^let (SOURCE_\w+) = prove\s*\(\s*`([^`]*)`');oldterms=list(pat.finditer(prior));newterms=list(pat.finditer(current));assert len(oldterms)==len(newterms)==21
changed=[]
for ot,nt,saved in zip(oldterms,newterms,repair['theorem_statements']):
 assert ot.group(1)==nt.group(1)==saved['name']and ot.group(2)==saved['old_statement']and nt.group(2)==saved['new_statement']
 assert re.sub(r'\s','',ot.group(2))==re.sub(r'\s','',nt.group(2))
 if ot.group(2)!=nt.group(2):changed.append(ot.group(1))
 ob=prior[ot.end():prior.find(';;',ot.end())+2];nb=current[nt.end():current.find(';;',nt.end())+2]
 assert ob==nb==saved['proof_body']and hashlib.sha256(ob.encode()).hexdigest()==saved['proof_body_sha256']
assert changed==repair['five_statement_whitespace_changes']and len(changed)==5
assert sha(repair['source_lexer']['path'])==repair['source_lexer']['sha256']
lexer=Path(repair['source_lexer']['path']).read_text().splitlines()
for excerpt in repair['retained_source_excerpts']:assert '\n'.join(lexer[excerpt['first_line']-1:excerpt['last_line']])+'\n'==excerpt['text']
assert not re.search(r'\b(new_axiom|mk_thm|CHEAT_TAC|Obj\.magic)\b',current)
assert re.findall(r'^open (\w+);;',current,re.M)==['Con_leche','Source_table_records']
assert len(base['new_sources'])==1;item=dict(base['new_sources'][0]);command=[arg.replace(base['build_directory'],q['build_directory'])for arg in item['command']]
assert command.count('-c')==command.count('-o')==command.count('-pp')==1
assert '-cmi-file'not in command and command[-3]==str(Path(q['build_directory'])/'source_actual_promise_protocol.ml')and command[-1]==str(Path(q['build_directory'])/'source_actual_promise_protocol.cmo')
assert item['unit']=='Source_actual_promise_protocol'and item['compiled_name']=='source_actual_promise_protocol.ml'
assert base['parent_identity']==q['current_boundary']['selected_parent_identity']and base['parent_identity']['pid']==3731
assert q['current_boundary']['selected_baseline_units']==429 and q['current_boundary']['native_live_count']==14 and q['current_boundary']['linux_terminal_historical_count']==48
bc=q['current_boundary'];assert sha(bc['reviewer']['path'])==bc['reviewer']['sha256']=='5335f95ceed3dfc5c8a8f6cd539e2f3e8d74c7bcbeb99001ec16b8f734e940c9'
assert sha(bc['expected_report']['path'])==bc['expected_report']['sha256']=='44e1072d47ccb5abe1c43b882fe39b8fdb76b6db2d9e4730b53e6dd344040236'
# Check actual compiler include resolution for the three direct initialized/
# quotation providers. The prospective fresh interface does not yet exist.
dirs=[Path(command[i+1])for i,v in enumerate(command)if v=='-I'];selected=[];comparisons=0
crcpat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M)
for unit in ['Hol_fast','Con_leche','Source_table_records']:
 path=next(d/(unit.lower()+'.cmi')for d in dirs if(d/(unit.lower()+'.cmi')).exists());assert sha(path)==pins[str(path)]
 info=subprocess.check_output([base['ocamlobjinfo'],str(path)],text=True,timeout=15);imports={n:h for h,n in crcpat.findall(info)}
 assert imports[unit]==base['expected_interface_crcs'][unit]
 for name,h in imports.items():assert base['expected_interface_crcs'][name]==h;comparisons+=1
 selected.append(dict(unit=unit,path=str(path),sha256=sha(path),self_crc=imports[unit],import_count=len(imports)))
lineage=Path(q['preserved_typeapp_source_compile']['path']);assert sha(lineage)==q['preserved_typeapp_source_compile']['sha256']=='bfabb74fceea6f350db53a5f5b061a92a67d57f69eb62151b397a751eb50616a'
receipt=json.loads(lineage.read_text());assert receipt['status']=='native_promise_protocol_source_built_not_executed'
for p,h in receipt['artifacts'].items():assert sha(p)==h
failure=Path(q['preserved_failed_attempt2']['path']);assert sha(failure)==q['preserved_failed_attempt2']['sha256']=='1bfe70c284f0ec322e05ea7db15ec2b067d082e70dbe7584d8910df7f1fc3048'
parents=None
if a.live_readback:
 td=Path(tempfile.mkdtemp(prefix='conleche-token-spacing-prebuild-'));po=td/'current14.json'
 r=subprocess.run([sys.executable,bc['reviewer']['path'],'--output',str(po)],capture_output=True,text=True,timeout=120)
 assert r.returncode==0,(r.stdout,r.stderr);assert sha(po)==bc['expected_report']['sha256'];parents=json.loads(po.read_text())
 assert parents['native_count']==14 and len(parents['complete_failed_request_chain'])==2
assert not Path(q['build_directory']).exists()
result=dict(status='compact_token_spacing_one_source_prebuild_review_passed_no_compile',reviewer_sha256=sha(__file__),proposal_sha256=sha(P),base_proposal_sha256=sha(basep),builder_sha256=sha(q['builder']),source_sha256=q['source']['sha256'],pins=len(pins),additional_pins=len(q['additional_pins']),selected_first_found_interfaces=selected,selected_interface_crc_comparisons=comparisons,exact_six_spaces_only=True,all21_whitespace_stripped_statements_identical=True,literal_statement_bytes_identical=False,five_changed_quotation_names=changed,all21_tactic_bodies_byte_identical=True,no_kernel_semantic_equivalence_claim=True,monitor_command_environment_preprocessor_abi_and_reap_unchanged=True,limits=limits,current_boundary=parents,live_readback_skipped=not a.live_readback,actual_compile_command=command,source_typeapp_and_failed_attempts_preserved=True,new_interface_or_object_crc_not_yet_known=True,no_compile_proof_fifo_parent_signal_or_container_action=True)
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(status=result['status'],output=str(out),sha256=sha(out)),indent=2))
