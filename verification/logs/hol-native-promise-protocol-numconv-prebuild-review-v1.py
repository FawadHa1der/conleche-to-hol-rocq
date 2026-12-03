"""Exact directed numeral repair review. Read-only objinfo/optional retention checks; no compiler or proof."""
from pathlib import Path
import argparse,hashlib,json,re,subprocess
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for buf in iter(lambda:f.read(1048576),b''):h.update(buf)
 return h.hexdigest()
def load(n,h):
 p=L/n;assert sha(p)==h,(n,sha(p));return p,json.loads(p.read_text())
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);ap.add_argument('--live-readback',action='store_true');opts=ap.parse_args()
out=Path(opts.output);assert not out.exists()
P,b=load('hol-native-promise-protocol-build-proposal-v3.json','63d478f27b50909e40eb057933e13e594461671c3f92bfd88ca0a0b2d5c99eeb')
O,old=load('hol-native-promise-protocol-build-proposal-v2.json','140eb64a2344fcc542fed5c7658519c25087dedeb3162d2b684356d8dbe57945')
Q,plan=load('hol-native-promise-protocol-numconv-repair-plan-v1.json','42b0104036be2d32cc04d66a4db6e97bee42b3cddb5b30bd71cf73afd2a42d50')
assert b['source_plan']==str(Q)and b['source_plan_sha256']==sha(Q)
assert sha(b['builder'])==b['builder_sha256']=='3675853a1dbe61d07aff9e888d1d6f2564a88acc85af2c1313c6bc9696d71bc3'
assert sha(old['builder'])==old['builder_sha256']=='61628a52e33caf623f34af38f14823cb3f562f0efda3aec7ef2b746183e779f7'
assert Path(b['builder']).read_text().replace(P.name,O.name)==Path(old['builder']).read_text()
for k in ['limits','compile_environment','expected_interface_crcs','preprocessor','ocamlobjinfo','object_reader','parent_identity','forbidden_required_initialized_globals']:
 assert b[k]==old[k],k
assert b['limits']==dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
assert b['parent_identity']==plan['selected_compiler_baseline']and b['parent_identity']['pid']==3731 and plan['selected_baseline_units']==429
assert len(b['new_sources'])==1;item=b['new_sources'][0];prior=old['new_sources'][0]
assert item['unit']==prior['unit']=='Source_actual_promise_protocol'
assert item['compiled_name']==prior['compiled_name']=='source_actual_promise_protocol.ml'
for k in ['available_globals','uses_reviewed_original_camlp5','source_open_dependencies','fresh_inferred_interface']:assert item[k]==prior[k]
assert len(item['available_globals'])==417 and not set(b['forbidden_required_initialized_globals'])&set(item['available_globals'])
assert item['command']==[argument.replace(old['build_directory'],b['build_directory'])for argument in prior['command']]
assert not Path(b['build_directory']).exists()
source=Path(item['source']);original=Path(prior['source'])
assert source==Path(plan['new_source'])and original==Path(plan['original_source'])
assert sha(source)==item['source_sha256']==plan['new_source_sha256']=='2232ab7abbe93f188dcca2248085f556aa17a3bfcf7c2e2fc9f5038b96825a32'
assert sha(original)==prior['source_sha256']==plan['original_source_sha256']=='650c3ac42c26d4c605b033d9b8363832c89558603b3c09893789f0e93f3d9b5d'
a=original.read_text();z=source.read_text();assert a==plan['original_source_text']and z==plan['new_source_text']
assert a.count(plan['exact_old_fragment'])==1 and a.replace(plan['exact_old_fragment'],plan['exact_new_fragment'])==z
assert plan['exact_old_fragment']=='ARITH_RULE `5=SUC(SUC(SUC(SUC(SUC 0))))`'
assert plan['exact_new_fragment']=='EQT_ELIM(NUM_REDUCE_CONV `5=SUC(SUC(SUC(SUC(SUC 0))))`)'
pat=r'(?m)^let (SOURCE_\w+) = prove\s*\(\s*`([^`]*)`'
olds=re.findall(pat,a);news=re.findall(pat,z);assert olds==news and len(news)==21
assert [dict(name=n,statement=t,sha256=hashlib.sha256(t.encode()).hexdigest())for n,t in news]==plan['theorem_statements']
assert re.findall(r'^ "([A-Z0-9_]+)",',z,re.M)==plan['planned_exports']
assert re.findall(r'^open (\w+);;',z,re.M)==['Con_leche','Source_table_records']
assert 'if hyp th<>[] || frees(concl th)<>[]'in z and not re.search(r'\b(?:new_axiom|mk_thm|CHEAT_TAC|Obj\.magic)\b',z)
core=Path(plan['binding_evidence']['core_source']);assert sha(core)==plan['binding_evidence']['core_source_sha256']=='e35a0b8515039c5ad3787abf4f1c2a4998ddb2ecefd8614acd4c454ecdf6710e'
lines=core.read_text().splitlines();assert lines[4449].startswith('let EQT_ELIM th =')and lines[29966]=='let NUM_REDUCE_CONV = DEPTH_CONV NUM_RED_CONV;;'
# Both failed attempts and original compiled source snapshot remain exact.
for row in plan['preserved_attempts']:assert sha(row['path'])==row['sha256']
stop=json.loads((L/'hol-native-promise-protocol-build-attempt2-source-stop.json').read_text())
for row in stop['attempt_files']:assert sha(row['path'])==row['sha256'] and Path(row['path']).read_text()==row['text']
assert stop['compiler_actual_exit_code']==2 and stop['helper_actual_exit_code']==1 and stop['no_initializer_or_proof_or_parent_action']
assert not (Path(old['build_directory'])/'source_actual_promise_protocol.cmo').exists()
assert not (Path(old['build_directory'])/'source_actual_promise_protocol.cmi').exists()
for key,value in old['pinned_files'].items():assert b['pinned_files'][key]==value
for path,h in b['pinned_files'].items():assert sha(path)==h,('changed input',path)
for provider in plan['direct_initialized_providers']:
 for pathkey,hkey in [('accepted_proposal','proposal_sha256'),('accepted_receipt','receipt_sha256'),('root_review','root_review_sha256')]:assert sha(provider[pathkey])==provider[hkey]
 for path,h in provider['triples'].items():assert sha(path)==h
con=next(x for x in plan['direct_initialized_providers']if x['unit']=='Con_leche');assert 'checker5-warm-attempt3' in con['accepted_receipt']
# First-found ABI checks exactly as the prior accepted reviewer.
dirs=[Path(item['command'][i+1])for i,x in enumerate(item['command'])if x=='-I']
assert all(not(directory/'source_actual_promise_protocol.cmi').exists()for directory in dirs)
pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M);selected=[];count=0
for unit in ['Hol_fast','Con_leche','Source_table_records']:
 candidates=[directory/(unit.lower()+'.cmi')for directory in dirs if(directory/(unit.lower()+'.cmi')).exists()];assert candidates
 path=candidates[0];assert str(path)in b['pinned_files']and sha(path)==b['pinned_files'][str(path)]
 text=subprocess.check_output([b['ocamlobjinfo'],str(path)],text=True,timeout=15);imports={n:h for h,n in pat.findall(text)};assert unit in imports
 for n,h in imports.items():assert b['expected_interface_crcs'][n]==h,(unit,n,h);count+=1
 selected.append(dict(unit=unit,selected_interface=str(path),sha256=sha(path),self_crc=imports[unit],imports=imports,objinfo_text=text))
parents=None
if opts.live_readback:
 q=L/'hol-native-fresh-table-inputs-retained-parents-review-v1.py';assert sha(q)=='b86a7e99bfb4cc059838b0d641fba7ecee1a4da11894a737e9233e1a4443191b'
 r=L/'hol-native-fresh-table-inputs-retained-parents-review-v1.json';assert sha(r)=='291bad97246698d96577f968152d6854c4ce6d6a28af9a1cff5716104fdcf186'
 run=subprocess.run(['python3',str(q)],capture_output=True,text=True,check=True,timeout=120);parents=json.loads(run.stdout);assert parents==json.loads(r.read_text())and parents['all_retained']==61
assert not Path(b['build_directory']).exists()
result=dict(status='promise_numconv_directed_repair_prebuild_passed_no_compiler_or_proof',proposal_sha256=sha(P),repair_plan_sha256=sha(Q),reviewer_sha256=sha(__file__),source_sha256=sha(source),
 all21_theorem_statements_byte_identical=True,exact_one_fragment_change=True,old_attempts_preserved=True,builder_only_proposal_path_changed=True,guards=b['limits'],
 first_found_interfaces=selected,interface_crc_comparisons=count,pinned_files=len(b['pinned_files']),initialized_globals=417,excluded_active_controllers=12,
 selected_baseline3731_429_unchanged=True,all61_retained=parents,live_readback_skipped=not opts.live_readback,
 actual_compiled_required_globals_unknown=True,no_original_interface_identity_claim_for_new_unit=True,no_compiler_proof_fifo_signal_or_parent_mutation=True)
assert not out.exists();out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(status=result['status'],report=str(out),sha256=sha(out)),indent=2))
