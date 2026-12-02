from pathlib import Path
import argparse,hashlib,json,subprocess,sys,tarfile
w=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight');r=w/'port';n=w/'.proof-native'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
parser=argparse.ArgumentParser();parser.add_argument('--export',action='store_true',required=True);args=parser.parse_args()
downstream=n/'main4418-downstream-proposal-v2.json';d=json.loads(downstream.read_text())
for path,h in d['helpers'].items():assert sha(path)==h,path
for path,h in d['existing_evidence'].items():assert sha(path)==h,path
for path,h in d['shared_metadata_baseline'].items():assert sha(r/path)==h,path
proposal=json.loads((n/'main4418-native-audit-proposal.json').read_text())
raw=json.loads((n/'main4418-native-kernel-receipt.json').read_text())
assert sha(n/'main4418-native-audit-proposal.json')==d['kernel_proposal_sha256']==raw['proposal_sha256']
assert raw['exit_code']==0 and raw['checker_exited_and_reaped'] and raw['all_four_assumption_categories_empty']
assert raw['new_objects']==proposal['new_objects'] and raw['guards']==proposal['guards']
assert sha(r/raw['kernel_log'])==raw['kernel_log_sha256']
subprocess.run([sys.executable,proposal['helper'],'--review-only'],check=True)
out=n/'main4418-native-export-receipt.json';assert not out.exists()
extra=json.loads((n/'main4418-extra.json').read_text())
for destination,source in d['durable_copies'].items():
 target=r/destination;data=Path(source).read_bytes()
 if target.exists():assert target.read_bytes()==data
 else:target.write_bytes(data)
 extra[destination]=sha(target)
for name in d['supplemental_files']:extra[name]=sha(r/name)
selfcopy=r/'verification/logs/rocq-parallel-post-commit-downstream-proposal-v2.json';assert not selfcopy.exists();selfcopy.write_bytes(downstream.read_bytes());extra[str(selfcopy.relative_to(r))]=sha(selfcopy)
ledger=r/'verification/logs/rocq-parallel-post-commit-closure-compile.log';assert not ledger.exists()
lines=['Compilation evidence ledger: no new controlled rebuild. The complete stopped attempt04 and successful attempt05 logs remain preserved at their original paths.']
for name,row in proposal['firstcheck_successes'].items():
 lines.append('PASSED '+name+' attempt='+row['attempt']+' source='+row['source_sha256']+' object='+row['object_sha256']+' receipt='+row['receipt_sha256']+' original_log='+row['log_sha256'])
lines.append('MAIN4418_FIRSTCHECK_EVIDENCE_PASS seconds='+str(proposal['firstcheck_seconds_sum'])+' peakKiB='+str(proposal['firstcheck_maximum_peak_rss_kib']))
ledger.write_text('\n'.join(lines)+'\n')
record_extra=n/'main4418-record-extra.json';assert not record_extra.exists();record_extra.write_text(json.dumps(extra,indent=2)+'\n')
archive=n/'main4418-export.tar';assert not archive.exists()
repo_files={**{name:proposal['source_files'][name]for name in ['rocq/'+m+'.v'for m in proposal['new_modules']]},**extra,proposal['kernel_log']:sha(r/proposal['kernel_log']),str(ledger.relative_to(r)):sha(ledger)}
repo_files.update(d['shared_metadata_baseline'])
with tarfile.open(archive,'w')as tar:
 for name,h in repo_files.items():assert sha(r/name)==h;tar.add(r/name,arcname='repo/'+name)
 for name,pair in proposal['new_objects'].items():
  for suffix,key in [('.v','source_sha256'),('.vo','object_sha256')]:
   path=Path(proposal['successful_source_object_snapshot'])/(name+suffix);assert sha(path)==pair[key];tar.add(path,arcname='build/'+path.name)
 for name,h in proposal['proposed_registration_files'].items():
  path=Path(proposal['proposed_registration_directory'])/Path(name).name;assert sha(path)==h;tar.add(path,arcname='repo/'+name)
 for key in ['new','order','frozen','prior-verified','native-new-objects','audited-new-objects','native-kernel-receipt','native-audit-proposal','record-extra']:
  path=n/('main4418-'+key+'.json');tar.add(path,arcname='metadata/conleche-main4418-'+key+'.json')
 tar.add(downstream,arcname='metadata/conleche-main4418-downstream-proposal-v2.json')
 for path in [Path('/tmp/conleche-main4418-record-v2.py')]:tar.add(path,arcname='metadata/'+path.name)
subprocess.run(['docker','cp',str(archive),'conleche-fidelity-audit:/tmp/conleche-main4418-export.tar'],check=True)
remote=d['remote_export_helper'];subprocess.run(['docker','cp',remote,'conleche-fidelity-audit:'+remote],check=True)
subprocess.run(['docker','exec','conleche-fidelity-audit','python3',remote],check=True)
subprocess.run(['docker','cp','conleche-fidelity-audit:/tmp/conleche-main4418-export-receipt.json',str(out)],check=True)
result=json.loads(out.read_text());assert result['all_pairs_verified']==4418 and result['kernel_receipt_sha256']==sha(n/'main4418-native-kernel-receipt.json')
print('MAIN4418 exact native objects/evidence exported; accepted host registrations/RESULTS/STATUS still unchanged; Docker recording remains separate.')
