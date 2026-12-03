# Filled with an exact GraphChoice checkpoint hash before execution or review.
from pathlib import Path
import json,hashlib,re,subprocess
R=Path('/work/port');L=R/'verification/logs';B=Path('/tmp/conleche-field-debug');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
BOOT_SHA='4724857611359b6ae7f4fab00b77dd5a9e7e87344d7ea83a7943488827b1d460'
boot=L/'hol-decoder-graph-union08-warm-checkpoint.json';assert sha(boot)==BOOT_SHA
base=json.loads(boot.read_text());pid=base['parent_pid'];proc=Path('/proc')/str(pid)
assert int((B/'decoder-graph-union08-server.pid').read_text())==pid
assert int((proc/'stat').read_text().rsplit(')',1)[1].split()[19])==base['parent_identity']['start_ticks']
assert (proc/'cmdline').read_bytes().replace(b'\0',b' ').decode()==base['parent_identity']['command']
assert sha(R/base['parent_identity_receipt'])==base['parent_identity_receipt_sha256']
assert sha(B/'kernel')==base['kernel_sha256']=='079641fe41cd375920322b3982319a0b82a48f9b028397952d0d828311d8635f'
assert sha(Path('/tmp/hol-decoder-graph-union08-baseline-units.txt'))==base['baseline_sha256']
for ext,key in [('.ml','server_source_sha256'),('.cmo','server_object_sha256'),('.cmi','server_interface_sha256')]:assert sha(Path('/tmp/conleche-decoder-graph-union08')/('decoder_graph_union08_server'+ext))==base[key]
assert all(not(t/'children').read_text().strip()for t in(proc/'task').iterdir())
assert not(B/'decoder-graph-union08-active.pid').exists()
assert (B/'decoder-graph-union08-debug.log').read_text().rstrip().endswith('[DECODER GRAPH UNION08 DEBUG READY]')
inv=L/'hol-pass-graph-ctor-complete-discovery-v1.json';assert sha(inv)=='9bbf7cebe09f6ce88dfe73b97643a07bedcc39d2f21615c96b867a120220bbda'
j=json.loads(inv.read_text());plan=L/'hol-pass-graph-lineage-stage-plan-v1.json';assert sha(plan)=='f06b465605ef378bf4515dabb139c8423fd7213e2693d65639f7a67df43ff702'
spec=json.loads(plan.read_text())['stages'][8];names=spec['units'];assert names==['Source_positivity_ctor_execution', 'Source_positivity_node_ctor_execution', 'Source_field_open_frame', 'Source_selected_field_images', 'Source_positivity_selected_field_frame', 'Source_normalized_field_member', 'Source_positivity_selected_leaf', 'Source_positivity_typed_field_origin', 'Source_positivity_selected_typed_path', 'Source_positivity_selected_generated_leaf', 'Source_positivity_executed_field_leaf', 'Source_k53_erasure_execution', 'Source_k53_rename_execution', 'Source_generated_k53_execution', 'Source_class_generated_k53_execution', 'Source_positivity_fitted_telescope_frames', 'Source_positivity_generated_normalized_execution', 'Source_positivity_classified_typed_leaf', 'Source_positivity_checked_frame_crest', 'Source_positivity_candidate_crest', 'Source_positivity_node_fitted_telescope', 'Source_positivity_expansion_frame_selection', 'Source_positivity_expansion_selected_datum', 'Source_positivity_expansion_forest_contexts', 'Source_positivity_expansion_prior_contexts', 'Source_positivity_expansion_true_contexts', 'Source_positivity_expansion_selected_true_contexts', 'Source_positivity_expansion_indexed_context', 'Source_positivity_expansion_named_metadata']
loaded=set(base['baseline_units']);assert len(loaded)==2682;assert loaded==set(Path('/tmp/hol-decoder-graph-union08-baseline-units.txt').read_text().split());assert not loaded.intersection(names);assert 'Source_fitted_actual_pass_graph_induction'not in names
# Reuse the authenticated old baseline inventory algorithm, stopping before
# any fresh-target inventory is read. It checks exact source/CMO identity.
helper=L/'hol-pass-graph-branch-compatibility-v1.py';assert sha(helper)=='ee04d8711113e2fa5fc84b4295473b60c4aba89209e5c43a41f6b6395fb30f67';ns={};code=helper.read_text().split("d=Path('/tmp/hol-actual-pass-graph-induction-discovery.json')")[0];exec(code,ns)
assert not ns['errors']and not ns['conflicts'];known=dict(ns['known']);sources=[];entries=[]
# Authenticate each exact extension from CtorComplete to the pinned union parent.
lineage=[];bp=boot
while True:
 bj=json.loads(bp.read_text())
 if bj['parent_pid']==94536:
  assert sha(bp)=='1b1b38d9cd19ca072dc66d542bfa8dbb50e48215660f6f22506650197e609283';break
 lineage.append((bp,bj));np=R/bj['bootstrap_checkpoint'];assert sha(np)==bj['bootstrap_checkpoint_sha256'];bp=np
for cp,cj in reversed(lineage):
 assert sha(R/cj['log'])==cj['log_sha256']
 for e in cj['source_receipts']:
  for key in ['source','object','interface']:assert sha(Path(e[key]))==e[key+'_sha256']
  for th in e['exports']:assert re.search(r'VERIFIED\] '+re.escape(th)+r'\b',(R/cj['log']).read_text()),(e['unit'],th,'inherited export')
  im=ns['imports'](Path(e['object']));cim=ns['imports'](Path(e['interface']));assert im[e['unit']]==cim[e['unit']]
  for n,crc in im.items():
   if n in known:assert known[n]==crc,(e['unit'],n,'inherited CRC conflict')
   if n in loaded:known[n]=crc
for n in names:
 f=j['files'][n];obj=Path(f['object']);src=R/f['source'];ev=j['dependency_receipts'][n];cp=R/ev['checkpoint'];assert sha(cp)==ev['checkpoint_sha256'];c=json.loads(cp.read_text());assert c.get('exit_code')==0 or 'passed'in c.get('status','')
 assert ev['files']==f['files']
 got=c.get('target_objects',{}).get(n)
 if got is None and n in c.get('module_exports',{}):
  got={'.ml':c['source_sha256'][f['source']],'.cmo':c['object_sha256'][n+'.cmo'],'.cmi':c.get('interface_sha256',{}).get(n+'.cmi')}
 assert got==f['files'],(n,'original sealed source/object/interface mismatch')
 assert ev['interface_evidence']=='exact_receipt_sha256'
 for ext,h in f['files'].items():assert sha(obj.with_suffix(ext))==h
 assert sha(src)==f['files']['.ml'];lp=None
 for pk,hk in [('target_log','target_log_sha256'),('log','kernel_log_sha256'),('log','log_sha256')]:
  if c.get(pk)and c.get(hk):
   p=R/c[pk];p=p if p.exists()else R/'verification'/c[pk]
   if p.exists()and sha(p)==c[hk]:lp=p;break
 assert lp is not None
 exports=re.findall(r'"([A-Z][A-Z0-9_]+)"\s*,\s*\1',src.read_text());assert exports
 for th in exports:assert re.search(r'VERIFIED\] '+re.escape(th)+r'\b',lp.read_text()),(n,th)
 info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);ci=subprocess.check_output(['ocamlobjinfo',str(obj.with_suffix('.cmi'))],text=True)
 im={n:c for c,n in re.findall(r'^\s*([0-9a-f]{32})\s+(\w+)$',info,re.M)};cim={n:c for c,n in re.findall(r'^\s*([0-9a-f]{32})\s+(\w+)$',ci,re.M)}
 assert im[n]==cim[n]
 if ev['interface_evidence']!='exact_receipt_sha256':assert im[n]==ev['sealed_cmo_self_interface_digest']
 known[n]=im[n]
 deps=set(info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split());deps.update(re.findall(r'^open ([A-Z][A-Za-z0-9_]*)\s*;;',src.read_text(),re.M));assert deps<=loaded,(n,deps-loaded)
 for dep,crc in im.items():
  if dep in known:assert known[dep]==crc,(n,dep,'stage CRC conflict')
  elif dep in loaded:raise AssertionError((n,dep,'missing authenticated inherited interface'))
 entries.append({'unit':n,'source':str(src),'source_sha256':sha(src),'object':str(obj),'object_sha256':sha(obj),'interface':str(obj.with_suffix('.cmi')),'interface_sha256':sha(obj.with_suffix('.cmi')),'exports':exports,'self_interface_crc':im[n],'origins':[{'receipt':str(cp.relative_to(R)),'receipt_sha256':sha(cp),'kernel_log':str(lp.relative_to(R)),'kernel_log_sha256':sha(lp),'interface_authentication':ev['interface_evidence'],'prior_interface_hash_recorded':ev['interface_evidence']=='exact_receipt_sha256'}]});loaded.add(n)
assert len(entries)==29 and sum(len(e['exports'])for e in entries)==42
for m in spec['individual_reference_replays']:
 assert sha(R/m['receipt'])==m['receipt_sha256'] and sha(R/m['log'])==m['log_sha256']
out={'status':'exact_sealed_stage_metadata_passed_no_replay','bootstrap_checkpoint':str(boot.relative_to(R)),'bootstrap_checkpoint_sha256':sha(boot),'parent_pid':pid,'parent_start_ticks':base['parent_identity']['start_ticks'],'entries':entries,'baseline_units':base['baseline_units'],'verifiers':[{'path':str(helper.relative_to(R)),'sha256':sha(helper)},{'path':str(inv.relative_to(R)),'sha256':sha(inv)},{'path':str(plan.relative_to(R)),'sha256':sha(plan)}],'measurement_reference':{'historical_group':spec['historical_group'],'individual_reference_replays':spec['individual_reference_replays'],'scope':'Exact new 29-unit subset is unmeasured. Historical timing references are authenticated separately; no upper bound is inferred and the unchanged 180-second guard applies.'},'fresh_modules_excluded':['Source_fitted_actual_pass_graph_induction'],'lineage_limit':'All 29 new units have exact original source/object/interface receipt hashes. Inherited baseline historical-interface limits remain; final fresh original-name all-source integrated replay remains required.'}
p=Path('/tmp/hol-decoder-graph-union09-preflight.json');assert not p.exists();p.write_text(json.dumps(out,indent=2)+'\n');print('PASS GRAPH UNION09 PREFLIGHT',len(entries),sum(len(e['exports'])for e in entries),sha(p))
