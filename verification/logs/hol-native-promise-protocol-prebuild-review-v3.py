"""Read-only exact review of one promise source compile proposal. Only objinfo metadata and optional existing read-only parent reviewers; no compiler/proof/session mutation."""
from pathlib import Path
import argparse,hashlib,json,re,subprocess
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);ap.add_argument('--live-readback',action='store_true');a=ap.parse_args()
output=Path(a.output);assert not output.exists(), 'review output must be fresh'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def read(name,expected):
 p=L/name;assert sha(p)==expected,(name,sha(p),expected)
 return p,json.loads(p.read_text())
p,b=read('hol-native-promise-protocol-build-proposal-v2.json','140eb64a2344fcc542fed5c7658519c25087dedeb3162d2b684356d8dbe57945')
q,d=read('hol-native-promise-protocol-source-plan-v2.json','e7d8e36b4dcdac49a19097cd15eafc3dfa554118004cc07c992f2c0573f25b15')
basepath,base=read('hol-native-fresh-table-inputs-build-proposal-v2.json','8b45ee0763118d5b10d7cdf98b450868f9d814497497d12819a7df0c84386753')
oldpath,old=read('hol-native-promise-protocol-build-proposal-v1.json','1b21bad93bc2c0376cc9f7ddb645ce55bd6e986afefe35219af37261f8c50a41')
oldplan,op=read('hol-native-promise-protocol-source-plan-v1.json','3830b0dd8cf8c899324fe0d11afea45558e25d9786916adc5be8e3d91aa1e8a6')
correction,corr=read('hol-native-fresh-table-inputs-provider-correction-v1.json','7f5b7b0881f2d787dd437c195db5a1211b919b37de7cf86bc84bc351a2ab80d6')
assert b['builder_sha256']=='61628a52e33caf623f34af38f14823cb3f562f0efda3aec7ef2b746183e779f7'
assert sha(b['builder'])==b['builder_sha256']
assert b['source_plan']==str(q) and b['source_plan_sha256']==sha(q)
# Source-only monitor comparison: normalized path/status/documentation must be byte-identical.
new=Path(b['builder']).read_text();orig=Path(base['builder']).read_text()
normalized=new.replace('Review-gated one archived promise-protocol source compile only.','Review-gated two fresh table-input source compiles only.').replace('hol-native-promise-protocol-build-proposal-v2.json','hol-native-fresh-table-inputs-build-proposal-v2.json').replace('native_promise_protocol_source_built_not_executed','native_fresh_table_inputs_sources_built_not_executed')
assert normalized==orig
assert sha(base['builder'])==base['builder_sha256']=='90434133333a243cac3ee7aae665b988eda2681f35f802617a0c72cd65718770'
assert b['limits']==base['limits']==dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
for key in ['compile_environment','expected_interface_crcs','preprocessor','ocamlobjinfo','object_reader','parent_identity','forbidden_required_initialized_globals']:
 assert b[key]==base[key],key
assert d['actual_baseline']==429 and d['saved_commit']=='a77c3708'
assert d['actual_parent']==b['parent_identity']==base['parent_identity']
assert b['parent_identity']['pid']==3731
# One exact old source, no derivative and no additional old provider replay.
assert len(b['new_sources'])==1
item=b['new_sources'][0]
assert item['unit']=='Source_actual_promise_protocol'
assert item['source']==d['source']==str(R/'port/hol-light/source_actual_promise_protocol.ml')
assert sha(item['source'])==item['source_sha256']==d['source_sha256']=='650c3ac42c26d4c605b033d9b8363832c89558603b3c09893789f0e93f3d9b5d'
s=Path(item['source']).read_text();assert s==d['source_text']
archive=Path(d['original_archive']);assert sha(archive)==d['original_archive_sha256']=='4eadd80cda5a7d54631b36c0fdf96b92814e5b95be59fffee66200527e335603'
arch=json.loads(archive.read_text());rows=[x for x in arch['sources']if x['path']=='hol-light/source_actual_promise_protocol.ml'];assert len(rows)==1
assert rows[0]['sha256']==sha(item['source']) and rows[0]['text']==s
exports=re.findall(r'^ "([A-Z0-9_]+)",',s,re.M)
assert len(exports)==21 and len(set(exports))==21 and exports==d['planned_exports']
assert re.findall(r'^open (\w+);;',s,re.M)==item['source_open_dependencies']==['Con_leche','Source_table_records']
assert not re.search(r'\b(?:new_axiom|mk_thm|CHEAT_TAC|Obj\.magic)\b',s)
assert 'if hyp th<>[] || frees(concl th)<>[]'in s
# Every compile argument must equal the accepted first table-input command except its own target paths.
expected=[]
for argument in base['new_sources'][0]['command']:
 if argument==base['build_directory']:expected.append(b['build_directory'])
 elif argument==base['build_directory']+'/source_context_exact.ml':expected.append(b['build_directory']+'/source_actual_promise_protocol.ml')
 elif argument==base['build_directory']+'/source_context_exact.cmo':expected.append(b['build_directory']+'/source_actual_promise_protocol.cmo')
 else:expected.append(argument)
assert item['command']==expected
assert item['available_globals']==base['new_sources'][0]['available_globals']
assert len(item['available_globals'])==417
assert {'Hol_fast','Con_leche','Source_table_records'}<=set(item['available_globals'])
assert not set(b['forbidden_required_initialized_globals'])&set(item['available_globals'])
assert not Path(b['build_directory']).exists(), 'prepared build directory already exists; exact launch evidence required'
assert old['new_sources']==b['new_sources'] and old['limits']==b['limits']
# Preserve and explicitly correct the false annotation. This check cannot bless foundation17 as Con_leche's origin.
oldcon=next(x for x in op['direct_initialized_providers']if x['unit']=='Con_leche')
assert 'foundation17' in oldcon['accepted_foundation_receipt']
con=next(x for x in d['direct_initialized_providers']if x['unit']=='Con_leche')
assert 'accepted_foundation_receipt'not in con
assert con['accepted_receipt']==str(L/'hol-native-checker5-warm-attempt3-checkpoint.json')
assert con['receipt_sha256']=='5f64eb3c49e71937f377551fb3144a9bf3ad9c86e09c9fe542f1eb526b14d8ef'
assert con['root_review']==str(L/'hol-native-checker5-endpoint-root-review.json')
assert con['root_review_sha256']=='a48a5639f8f4eaeee9d063fcbb87bbc0d6373ea383f9a8eaa0e2ae730d4b429b'
providers=[]
for provider in d['direct_initialized_providers']:
 for pathkey,hkey in [('accepted_proposal','proposal_sha256'),('accepted_receipt','receipt_sha256'),('root_review','root_review_sha256')]:
  assert sha(provider[pathkey])==provider[hkey]
 for path,h in provider['triples'].items():assert sha(path)==h
 providers.append(dict(unit=provider['unit'],receipt=provider['accepted_receipt'],receipt_sha256=provider['receipt_sha256'],triples=provider['triples']))
assert set(x['unit']for x in providers)=={'Con_leche','Source_table_records'}
assert all('/checker5/con_leche.'in x for x in con['triples']) and len(con['triples'])==3
# All inherited pins must be unchanged; extra pins only authenticate the new archived source/proposal route.
assert all(b['pinned_files'].get(k)==v for k,v in base['pinned_files'].items())
for path,h in b['pinned_files'].items():assert sha(path)==h,('changed pinned input',path)
# Identical selected-interface procedure to the accepted fresh-table reviewer.
# Only metadata tools are called here: no compiler, preprocessor or HOL initializer.
dirs=[Path(item['command'][i+1])for i,x in enumerate(item['command'])if x=='-I']
assert all(not (directory/'source_actual_promise_protocol.cmi').exists()for directory in dirs)
pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M)
selected=[];crc_comparisons=0
for unit in ['Hol_fast','Con_leche','Source_table_records']:
 candidates=[directory/(unit.lower()+'.cmi')for directory in dirs if (directory/(unit.lower()+'.cmi')).exists()]
 assert candidates,unit
 path=candidates[0];assert str(path)in b['pinned_files'] and sha(path)==b['pinned_files'][str(path)]
 text=subprocess.check_output([b['ocamlobjinfo'],str(path)],text=True,timeout=15)
 imports={n:h for h,n in pat.findall(text)};assert unit in imports
 for n,h in imports.items():assert b['expected_interface_crcs'][n]==h,(unit,n,h);crc_comparisons+=1
 selected.append(dict(unit=unit,selected_interface=str(path),sha256=sha(path),self_crc=imports[unit],imports=imports,objinfo_text=text))
# Optional readback is exactly the existing accepted endpoint and all60-parent reviewers.
endpoint=None;parents=None
if a.live_readback:
 endpoint_script=L/'hol-native-static-fourth32-endpoint-review-v1.py'
 parents_script=L/'hol-native-static-fourth32-retained-parents-review-v1.py'
 endpoint_saved=L/'hol-native-static-fourth32-endpoint-review-v1.json'
 parents_saved=L/'hol-native-static-fourth32-retained-parents-review-v1.json'
 assert sha(endpoint_script)=='1bcd3252d4b053efb6ac01d4b55125a8124828f79b05f04d4e86125a40822ecc'
 assert sha(parents_script)=='91058ff926097a91f7991238fefd9c02fd5a09d1696e5f40cf204ef086e73c9e'
 assert sha(endpoint_saved)=='6416934eef0d5532f5209f250f3dddba512999ad8f441b6168c2b0e8b7fd4ad4'
 assert sha(parents_saved)=='b9dd5e9b5436285c973366d351029d7c96ddcc1c7b99569c83bb1cf5957eaca5'
 r=subprocess.run(['python3',str(endpoint_script),'--checkpoint',str(L/'hol-native-static-fourth32-warm-attempt1-checkpoint.json'),'--checkpoint-sha256','b9667be87b2fc69c9add99c25fc9d99431543abb82c26df36bd27118b76fc2a9'],capture_output=True,text=True,check=True,timeout=240)
 endpoint=json.loads(r.stdout);assert endpoint==json.loads(endpoint_saved.read_text())
 r=subprocess.run(['python3',str(parents_script)],capture_output=True,text=True,check=True,timeout=120)
 parents=json.loads(r.stdout);assert parents==json.loads(parents_saved.read_text())
assert not Path(b['build_directory']).exists()
report=dict(status='read_only_promise_prebuild_review_passed_no_compiler_or_proof',proposal=str(p),proposal_sha256=sha(p),source_plan=str(q),source_plan_sha256=sha(q),
 builder=b['builder'],builder_sha256=b['builder_sha256'],reviewer_sha256=sha(__file__),
 source_sha256=sha(item['source']),source_statement_and_all_body_bytes_unchanged=True,
 planned_modules=1,planned_exports=21,missing_original_providers=0,initialized_globals=417,excluded_active_controllers=12,
 source_provider_receipts=providers,provenance_correction=str(correction),provenance_correction_sha256=sha(correction),
 inherited_pinned_file_count=len(base['pinned_files']),checked_pinned_file_count=len(b['pinned_files']),
 normalized_builder_monitor_cleanup_byte_identical=True,compile_command_exact_except_own_paths=True,guards=b['limits'],
 selected_interfaces=selected,interface_crc_comparisons=crc_comparisons,all60_retained=parents,old_endpoint=endpoint,actual_live_parent_rechecked=a.live_readback,explicit_source_only_boundary='CMI metadata is read with the pinned objinfo tool. Optional --live-readback reuses the exact accepted endpoint/all60-parent read-only verifiers. No signal, queue, fork or HOL load is performed; launch admission still requires a separate grant.',
 compiled_required_globals_known=False,quotations_parsed=False,theorem_initializers_executed=False,kernel_proof_accepted=False,
 proof_future_gate='After actual compile review, separate admission and direct 21-export/three-axiom auditor controls and guarded replay require their own exact review and sole slot release.')
out=output;assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(dict(status=report['status'],report=str(out),sha256=sha(out),reviewer_sha256=sha(__file__),pins=report['checked_pinned_file_count']),indent=2))
