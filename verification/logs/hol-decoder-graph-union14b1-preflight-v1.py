# Filled with an exact GraphChoice checkpoint hash before execution or review.
from pathlib import Path
import json,hashlib,re,subprocess
R=Path('/work/port');L=R/'verification/logs';B=Path('/tmp/conleche-field-debug');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
BOOT_SHA='afa1b76ce1e8cbe3b0303fc1b3f6f8bd1aaab300473f5ccee3480da9e5a2a42c'
boot=L/'hol-decoder-graph-union14a-warm-checkpoint.json';assert sha(boot)==BOOT_SHA
base=json.loads(boot.read_text());pid=base['parent_pid'];proc=Path('/proc')/str(pid)
assert int((B/'decoder-graph-union14a-server.pid').read_text())==pid
assert int((proc/'stat').read_text().rsplit(')',1)[1].split()[19])==base['parent_identity']['start_ticks']
assert (proc/'cmdline').read_bytes().replace(b'\0',b' ').decode()==base['parent_identity']['command']
assert sha(R/base['parent_identity_receipt'])==base['parent_identity_receipt_sha256']
assert sha(B/'kernel')==base['kernel_sha256']=='079641fe41cd375920322b3982319a0b82a48f9b028397952d0d828311d8635f'
assert sha(Path('/tmp/hol-decoder-graph-union14a-baseline-units.txt'))==base['baseline_sha256']
for ext,key in [('.ml','server_source_sha256'),('.cmo','server_object_sha256'),('.cmi','server_interface_sha256')]:assert sha(Path('/tmp/conleche-decoder-graph-union14a')/('decoder_graph_union14a_server'+ext))==base[key]
assert all(not(t/'children').read_text().strip()for t in(proc/'task').iterdir())
assert not(B/'decoder-graph-union14a-active.pid').exists()
assert (B/'decoder-graph-union14a-debug.log').read_text().rstrip().endswith('[DECODER GRAPH UNION14A DEBUG READY]')
inv=L/'hol-pass-graph-ctor-complete-discovery-v1.json';assert sha(inv)=='9bbf7cebe09f6ce88dfe73b97643a07bedcc39d2f21615c96b867a120220bbda'
j=json.loads(inv.read_text());plan=L/'hol-pass-graph-lineage-stage-plan-v1.json';assert sha(plan)=='f06b465605ef378bf4515dabb139c8423fd7213e2693d65639f7a67df43ff702'
spec=json.loads(plan.read_text())['stages'][13];split=L/'hol-pass-graph-union14b-split-plan-v1.json';assert sha(split)=='5ff2e54c32d4bac854a7b657036795e246d6876c152c812c9f8054f3e6a863b4';partition=json.loads(split.read_text());assert partition['unchanged_units']==spec['units'];assert [n for part in partition['stages']for n in part['units']]==spec['units'];names=next(part['units']for part in partition['stages']if part['id']=='14b1');assert names==['Source_positivity_ambient_supported_named', 'Source_positivity_ambient_nonroot_executed_descent', 'Source_positivity_ambient_nonroot_typed_owner_fit']
failed=R/'verification/logs/hol-decoder-graph-union14b-stopped-attempt-v1.json';assert sha(failed)=='798f27cf0654a211847739216e9bf4df0c546bc087d83360f4e72477a60eb1cb';failure=json.loads(failed.read_text());assert not failure['new_parent_accepted'];assert sha(R/failure['log'])==failure['log_sha256'];assert sha(R/failure['helper'])==failure['helper_sha256'];assert sha(R/failure['preflight'])==failure['preflight_sha256']
parent_partition=R/'verification/logs/hol-pass-graph-union14-split-plan-v1.json';assert sha(parent_partition)=='e4d01ce7d682128cb5ff979f1c7d699eccdf0b76f744880a7071874b82e76d8b';original_failed=R/'verification/logs/hol-decoder-graph-union14-stopped-attempt-v1.json';assert sha(original_failed)=='6766cdecc0e5561831ee37d1f910d088521b106613664488dc60f743c7a4814d';original_failure=json.loads(original_failed.read_text());assert not original_failure['new_parent_accepted'];assert sha(R/original_failure['log'])==original_failure['log_sha256'];assert sha(R/original_failure['helper'])==original_failure['helper_sha256'];assert sha(R/original_failure['preflight'])==original_failure['preflight_sha256']
loaded=set(base['baseline_units']);assert len(loaded)==2818;assert loaded==set(Path('/tmp/hol-decoder-graph-union14a-baseline-units.txt').read_text().split());assert not loaded.intersection(names);assert 'Source_fitted_actual_pass_graph_induction'not in names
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
assert len(entries)==3 and sum(len(e['exports'])for e in entries)==3
for m in spec['individual_reference_replays']:
 assert sha(R/m['receipt'])==m['receipt_sha256'] and sha(R/m['log'])==m['log_sha256']
out={'status':'exact_sealed_stage_metadata_passed_no_replay','bootstrap_checkpoint':str(boot.relative_to(R)),'bootstrap_checkpoint_sha256':sha(boot),'parent_pid':pid,'parent_start_ticks':base['parent_identity']['start_ticks'],'entries':entries,'baseline_units':base['baseline_units'],'verifiers':[{'path':str(parent_partition.relative_to(R)),'sha256':sha(parent_partition)},{'path':str(original_failed.relative_to(R)),'sha256':sha(original_failed)},{'path':str(failed.relative_to(R)),'sha256':sha(failed)},{'path':str(split.relative_to(R)),'sha256':sha(split)},{'path':str(helper.relative_to(R)),'sha256':sha(helper)},{'path':str(inv.relative_to(R)),'sha256':sha(inv)},{'path':str(plan.relative_to(R)),'sha256':sha(plan)}],'measurement_reference':{'historical_group':spec['historical_group'],'individual_reference_replays':spec['individual_reference_replays'],'scope':'Exact new 3-unit subset is unmeasured. Historical timing references are authenticated separately; no upper bound is inferred and the unchanged 180-second guard applies.'},'fresh_modules_excluded':['Source_fitted_actual_pass_graph_induction'],'lineage_limit':'All 3 new units have exact original source/object/interface receipt hashes. Inherited baseline historical-interface limits remain; final fresh original-name all-source integrated replay remains required.'}
p=Path('/tmp/hol-decoder-graph-union14b1-preflight.json');assert not p.exists();p.write_text(json.dumps(out,indent=2)+'\n');print('PASS GRAPH UNION14B1 PREFLIGHT',len(entries),sum(len(e['exports'])for e in entries),sha(p))
