"""Read-only source-build endpoint and exact four-unit replay selection. No compiler, initializer, FIFO, process signal or parent command."""
from pathlib import Path
import argparse,hashlib,importlib.util,json,re,subprocess
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def load(p):return json.loads(Path(p).read_text())
ap=argparse.ArgumentParser();ap.add_argument('--output');a=ap.parse_args()
P=L/'hol-native-checked-parts3-source-build-proposal-v1.json';assert sha(P)=='8060ddeb77e075a44a16e2dde7fc6a7332606d90185ad97d09110f0db8dbecae';p=load(P)
C=R/'.proof-native/hol-restoration-v1/checked-parts3-source-build-v1/build-checkpoint.json';assert sha(C)=='67d6a42d43c5c5709c3d26768ef2b786ac32a63df2b2345f93085af5f1e5ecea';c=load(C)
assert c['status']=='native_checked_parts3_sources_compiled_not_executed'and c['theorem_initializers_not_executed']and c['proposal_sha256']==sha(P)
for f,h in p['pinned_files'].items():assert sha(f)==h,('input',f)
assert sha(p['builder'])==p['builder_sha256']
for f,h in c['artifacts'].items():assert sha(f)==h,('actual output',f)
basepath=L/'hol-native-checked-parts56-warm-attempt2-checkpoint.json';assert sha(basepath)=='052d77acd182d932559abcbf8f24467dea85f1f1887ae43c397d423f9fb3f197';base=load(basepath)
oldplan=load(L/'hol-native-checked-parts56-control-plan-v1.json');forbidden=oldplan['future_uninitialized_globals'];assert len(forbidden)==7
assert len(base['new_baseline_units'])==282 and base['new_parent_identity']['pid']==25967
available=set(base['new_baseline_units'])-set(forbidden);expected=dict(p['expected_interface_crcs'])
# The latest control objects add ABI constraints, not proof premises.
oldbuild=load(L/'hol-native-checked-parts56-build-attempt3-checkpoint.json')
for x in oldbuild['new_source_outputs']:
 for n,h in x['imports'].items():
  if n in expected:assert expected[n]==h
  expected[n]=h
spec=importlib.util.spec_from_file_location('reader',p['object_reader']);reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
def descriptor(path):
 raw=Path(path).read_bytes();off=int.from_bytes(raw[12:16],'big');return reader.unit(reader.Decoder(raw[off:]).decode())
pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M)
count=0;records=[]
def object_info(path):
 text=subprocess.check_output([p['ocamlobjinfo'],str(path)],text=True,timeout=15)
 old=Path(str(path)+'.objinfo.txt')
 if old.exists():assert old.read_text()==text,('objinfo output',path)
 return {n:h for h,n in pat.findall(text)}
def check(unit,src,obj,cmi,exports,array,expected_descriptor=None):
 global count
 source=Path(src).read_text();assert re.findall(r'"([A-Z][A-Z0-9_]+)"\s*,',source[source.index('let '+array):])==exports
 assert 'hyp th' in source[source.index('let '+array):]
 guards='frees' in source[source.index('let '+array):]
 imps=object_info(obj);cmimps=object_info(cmi)
 assert imps[unit]==cmimps[unit]
 for group in [imps,cmimps]:
  for n,h in group.items():
   if n in expected:assert expected[n]==h,(unit,n,h,expected[n]);count+=1
   else:assert n==unit,(unit,'unaccounted CRC',n);expected[n]=h
 desc=descriptor(obj)
 if expected_descriptor is not None:assert desc==expected_descriptor
 needed=set(desc['required_initializers']+desc['relocation_get_compunits']);opens=re.findall(r'^open\s+(\w+)',source,re.M)
 assert desc['name']==unit and desc['provided_compunits']==[unit]
 assert not (set(forbidden)&(needed|set(imps)|set(opens)))
 assert needed|set(opens)<=available,(unit,sorted((needed|set(opens))-available))
 markers=re.findall(r'Printf.printf\s+"([^"\n]*VERIFIED[^"\n]*)"',source)
 assert len(markers)==1 and '%s' in markers[0]
 marker=markers[0].split('%s')[0]
 rec=dict(unit=unit,source=str(src),source_sha256=sha(src),cmo=str(obj),cmo_sha256=sha(obj),cmi=str(cmi),cmi_sha256=sha(cmi),self_crc=imps[unit],imports=imps,cmi_imports=cmimps,descriptor=desc,source_open_dependencies=opens,export_array=array,exports=exports,original_markers=[marker+e for e in exports],source_hyp_guard=True,source_frees_guard=guards)
 available.add(unit);records.append(rec);return rec
assert len(c['commands'])==len(c['new_source_outputs'])==len(p['new_sources'])==3
for item,result,out in zip(p['new_sources'],c['commands'],c['new_source_outputs']):
 unit=item['unit'];assert unit==out['unit'];assert result['command']==item['command']
 assert result['passed'] and result['exit_code']==0 and result['remaining_group']==result['cleanup']==[] and result['guard_stop']is None and result['exception']is None
 assert result['deadline_seconds']==30 and result['group_rss_cap_kib']==1048576 and result['prelaunch_free_floor_kib']==6291456
 assert result['seconds']<=30 and result['peak_group_rss_kib']<=1048576 and result['minimum_free_kib']>=2097152 and result['minimum_free_percent']>=20
 assert sha(result['log'])==result['log_sha256']
 assert sha(item['source'])==sha(out['compiled_source'])==out['source_sha256']==item['source_sha256']
 assert sha(out['cmo'])==out['cmo_sha256'] and sha(out['cmi'])==out['cmi_sha256']==item['retained_interface_sha256']==sha(item['retained_interface'])
 assert out['historical_interface_byte_hash_recorded']is False
 orig=load(item['original_source_and_object_receipt']);assert sha(item['original_source_and_object_receipt'])==item['original_source_and_object_receipt_sha256'];assert orig['exit_code']==0
 stem=unit[0].lower()+unit[1:];assert orig['runtime_source_sha256']['hol-light/'+stem+'.ml']==item['source_sha256'];assert orig['runtime_object_sha256'][unit+'.cmo']==sha(item['old_object_evidence'])==item['old_object_evidence_sha256']
 rec=check(unit,Path(out['compiled_source']),Path(out['cmo']),Path(out['cmi']),item['expected_exports'],item['export_array'],out['descriptor'])
 assert rec['imports']==out['imports'] and rec['self_crc']==item['expected_self_crc']
 olddesc=descriptor(item['old_object_evidence']);assert set(olddesc['required_initializers']+olddesc['relocation_get_compunits'])==set(rec['descriptor']['required_initializers']+rec['descriptor']['relocation_get_compunits'])==set(item['expected_required_globals'])
 rec.update(provenance='fresh source-built implementation with compiler signature inclusion against current retained ABI; theorem initializer not yet executed',historical_interface_byte_hash_recorded=False,build_receipt=str(C),build_receipt_sha256=sha(C),original_source_and_old_object_receipt=item['original_source_and_object_receipt'],original_source_and_old_object_receipt_sha256=item['original_source_and_object_receipt_sha256'],native_proof_timing_unmeasured=True)
snapfile=L/'hol-native-checked-parts1-snapshot-v1.json';assert sha(snapfile)=='6f9bf128919755403d7f452420533146aeb687902fa4520b8de78cc59711023b';snap=load(snapfile)
prfile=L/'hol-native-checked-parts1-provider-review-v1.json';assert sha(prfile)=='40476b49c841744d14b85b774642f698975b6211b9747393f5bff4fe3cfe64f4';pr=load(prfile)
paths={x['kind']:Path(x['snapshot'])for x in snap['records']}
for x in snap['records']:assert sha(x['snapshot'])==x['sha256']
origpath=R/pr['original_receipt'];assert sha(origpath)==pr['original_receipt_sha256'];orig=load(origpath);unit=snap['unit'];stem=unit[0].lower()+unit[1:]
assert orig['exit_code']==0
for kind,key,suffix in [('source','source_sha256','.ml'),('object','object_sha256','.cmo'),('interface','interface_sha256','.cmi')]:
 vals=orig[key];assert sha(paths[kind]) in vals.values(),(kind,vals)
assert orig['module_exports'][unit]==pr['expected_exports'];assert sha(R/pr['original_log'])==pr['original_log_sha256']
rec=check(unit,paths['source'],paths['object'],paths['interface'],pr['expected_exports'],'source_projection_checked_parts_theorems',pr['descriptor'])
assert all(m in (R/pr['original_log']).read_text()for m in rec['original_markers'])
assert rec['imports']==pr['imports']['.cmo']and rec['cmi_imports']==pr['imports']['.cmi']
rec.update(provenance='unchanged original source/CMO/CMI exactly bound to successful original receipt and export marker',historical_interface_byte_hash_recorded=True,original_receipt=str(origpath),original_receipt_sha256=sha(origpath),original_log=str(R/pr['original_log']),original_log_sha256=pr['original_log_sha256'],original_linux_whole_cohort_seconds=0.31,native_proof_timing_unmeasured=True)
assert len(records)==4 and sum(len(x['exports'])for x in records)==9
assert [x['source_frees_guard']for x in records]==[False,True,True,True]
result=dict(status='fresh3_build_endpoint_and_original_checked_parts_provider_metadata_verified_no_replay',reviewer_sha256=sha(__file__),build_proposal_sha256=sha(P),build_receipt=str(C),build_receipt_sha256=sha(C),input_pins=len(p['pinned_files']),actual_output_files=len(c['artifacts']),source_compile_commands=3,compiler_exit_codes=[x['exit_code']for x in c['commands']],compiler_groups_reaped=True,all_actual_output_hashes_verified=True,old_object_required_globals_equal_new=True,original_checked_parts_triple_and_log_verified=True,self_import_crc_comparisons=count,native_parent_receipt=str(basepath),native_parent_receipt_sha256=sha(basepath),native_parent_identity=base['new_parent_identity'],native_baseline_units=282,uninitialized_controllers=forbidden,proof_units=4,exports=9,topological_order=[x['unit']for x in records],records=records,all_expected_interface_crcs=expected,scope='Build verification only. None of the eight fresh-source theorems or original checked-parts export has executed on this native lineage. Direct hyp and frees audit is required for every future export, especially the four Large_prop_runs exports whose original initializer only checked hypotheses. Current retained ABI interface bytes for fresh3 are not claimed historical. All55 parents retained; no parent/process inspection or mutation by this reviewer.')
text=json.dumps(result,indent=2)+'\n'
if a.output:
 out=Path(a.output);assert not out.exists();out.write_text(text)
print(text,end='')
