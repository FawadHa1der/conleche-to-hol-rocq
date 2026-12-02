from pathlib import Path
import hashlib,json,tarfile,tempfile,shutil
r=Path('/work/port');b=Path('/tmp/conleche-render-corrected-main');sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
out=Path('/tmp/conleche-main4418-export-receipt.json');assert not out.exists()
with tempfile.TemporaryDirectory(prefix='main4418-export-',dir='/tmp')as temp:
 t=Path(temp)
 with tarfile.open('/tmp/conleche-main4418-export.tar')as archive:
  members=archive.getmembers();assert all(m.isfile()and not m.name.startswith('/')and '..'not in Path(m.name).parts for m in members)
  assert len({m.name for m in members})==len(members)
  for member in members:
   target=t/member.name;target.parent.mkdir(parents=True,exist_ok=True)
   with archive.extractfile(member)as source:target.write_bytes(source.read())
 p=json.loads((t/'metadata/conleche-main4418-native-audit-proposal.json').read_text())
 downstream=json.loads((t/'metadata/conleche-main4418-downstream-proposal-v2.json').read_text())
 assert downstream['kernel_proposal_sha256']==sha(t/'metadata/conleche-main4418-native-audit-proposal.json')
 for path,h in downstream['shared_metadata_baseline'].items():assert sha(t/'repo'/path)==h,path
 raw=t/'metadata/conleche-main4418-native-kernel-receipt.json';receipt=json.loads(raw.read_text())
 assert receipt['exit_code']==0 and receipt['all_four_assumption_categories_empty'] and receipt['checker_exited_and_reaped']
 assert receipt['proposal_sha256']==sha(t/'metadata/conleche-main4418-native-audit-proposal.json')
 priorpath=r/p['prior_checkpoint'];assert sha(priorpath)==p['prior_checkpoint_sha256'];prior=json.loads(priorpath.read_text())
 assert len(prior['objects'])==4410 and len(p['new_objects'])==8
 for name,pair in prior['objects'].items():
  assert sha(r/'rocq'/(name+'.v'))==pair['source_sha256']
  for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(b/(name+ext))==pair[key]
 for path,h in p['original_registration_files'].items():assert sha(r/path)==h,path
 for name,pair in p['new_objects'].items():
  for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(t/'build'/(name+ext))==pair[key]
 extra=json.loads((t/'metadata/conleche-main4418-record-extra.json').read_text())
 for path,h in extra.items():assert sha(t/'repo'/path)==h,path
 for path,h in p['proposed_registration_files'].items():assert sha(t/'repo'/path)==h,path
 assert sha(t/'repo'/receipt['kernel_log'])==receipt['kernel_log_sha256']
 for directory,destination in [('repo',r),('build',b),('metadata',Path('/tmp'))]:
  for path in (t/directory).rglob('*'):
   if path.is_file():target=destination/path.relative_to(t/directory);target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(path,target)
 for name,pair in {**prior['objects'],**p['new_objects']}.items():
  assert sha(r/'rocq'/(name+'.v'))==pair['source_sha256']
  for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(b/(name+ext))==pair[key]
 for path,h in p['proposed_registration_files'].items():assert sha(r/path)==h
 out.write_text(json.dumps({'status':'exact_native_objects_and_evidence_exported_no_kernel_rerun','all_pairs_verified':4418,'prior_pairs_preserved':4410,'new_pairs_exported':8,'kernel_receipt_sha256':sha(raw),'proposal_sha256':receipt['proposal_sha256'],'full_port_complete':False},indent=2)+'\n')
print('MAIN4418 Docker mirror4418 pairs verified; no proof/compiler invoked')
