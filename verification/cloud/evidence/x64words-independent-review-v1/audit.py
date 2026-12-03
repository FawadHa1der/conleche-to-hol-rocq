"""Independent read-only audit of the actual completed Linux X64Words pilot."""
from pathlib import Path
import datetime,hashlib,json,re
ROOT=Path(__file__).resolve().parents[4]
BUILD=Path('/workspace/.proof-native/linux-x64words-pilot-v1')
ARCHIVE=ROOT/'verification/cloud/evidence/x64words-pilot-v1'
OUT=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
identity=json.loads((BUILD/'identity.json').read_text());plan=json.loads((BUILD/'source-plan.json').read_text())
assert identity['driver_sha256']=='37bcd6099cccceed07936b69f7df7d89bfba04ac334f6814e23df155dfc6fd75'
assert sha(ROOT/'verification/cloud/evidence/rocq-helper-identity-review/rocq_fresh-before.py')==identity['driver_sha256']
assert 'dependency_helper_sha256' not in identity
assert sha(ROOT/'verification/cloud/linux_job.py')==identity['runner_sha256']=='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'
assert sha(ROOT/'verification/cloud/rocq_fresh.py')=='b640fdbc3a6027ef85de1561dd918f8cf225321e6c39f4fd38bc48d046ce826f'
assert sha(BUILD/'source-plan.json')==identity['plan_sha256']
assert plan['targets']==plan['order']==['X64Words'] and set(plan['modules'])=={'X64Words'}
source_hash=sha(BUILD/'X64Words.v');object_hash=sha(BUILD/'X64Words.vo')
assert source_hash==sha(ROOT/'rocq/X64Words.v')==plan['modules']['X64Words']['sha256']
assert plan['modules']['X64Words']['imports']==[]
accepted=ROOT/'verification/x64/checker-typed-name-string-projection-checkpoint.json'
assert sha(accepted)=='29e092855e613083e25bba4efc3be18712504b3565cddda538dd30a835b925b5'
cp=json.loads(accepted.read_text());assert {**cp['dependencies'],**cp['targets']}['X64Words']['source_sha256']==source_hash
for path,digest in identity['source_provenance']['records'].items():assert sha(path)==digest
prefix=Path(identity['runtime']['ROCQLIB']).parents[1]
for rel,digest in identity['library_sha256'].items():assert sha(prefix/rel)==digest,rel
assert len(identity['library_sha256'])==8047
for name,digest in identity['tool_sha256'].items():assert sha(prefix/'bin'/name)==digest
receipts=[]
for attempt in (BUILD/'evidence').iterdir():
 p=attempt/'receipt.json';r=json.loads(p.read_text());assert r['status']=='command_passed_not_proof_accepted' and r['exit_code']==0 and r['failure'] is None
 assert r['cwd']==str(BUILD) and r['runner_sha256']==identity['runner_sha256'] and not r['proof_acceptance'] and not r['full_port_complete']
 assert sha(r['executable']['path'])==r['executable']['sha256']
 assert str(Path(r['command'][0]).resolve())==r['executable']['path']
 for name,digest in r['evidence_files'].items():assert Path(name).name==name and sha(attempt/name)==digest
 request=json.loads((attempt/'request.json').read_text())
 for key in ['command','cwd','executable','inputs','expected_outputs','runner_sha256','policy']:assert r[key]==request[key]
 for path,digest in {**r['inputs'],**r['outputs']}.items():assert sha(path)==digest
 assert set(r['expected_outputs'])==set(r['outputs'])
 admission=json.loads((attempt/'admission.json').read_text());final=json.loads((attempt/'final-memory.json').read_text())
 assert admission['effective_headroom_bytes']>=r['policy']['rss_cap_bytes']+r['policy']['reserve_bytes']
 assert r['sampled_peak_group_rss_bytes']<=r['policy']['rss_cap_bytes'] and r['minimum_headroom_bytes']>=r['policy']['reserve_bytes']
 for before,after in zip(admission['cgroups'],final['cgroups']):
  assert before['path']==after['path']
  for key in ['oom','oom_kill']:assert after['events'].get(key,0)==before['events'].get(key,0)
 archive=ARCHIVE/'commands'/attempt.name
 for file in attempt.iterdir():assert sha(file)==sha(archive/file.name)
 receipts.append((attempt,r))
receipts.sort(key=lambda item:item[1]['started_utc'])
assert len(receipts)==7
for (_,before),(_,after) in zip(receipts,receipts[1:]):assert before['finished_utc']<=after['started_utc']
expected=[['coqc','--version'],['ocamlc','-version'],['coqc','-where'],['coqdep','-sort','-R','.','ConLeche','X64Words.v'],['coqdep','-R','.','ConLeche','X64Words.v'],['coqc','-q','-R','.','ConLeche','X64Words.v'],['coqchk','-silent','-o','-R','.','ConLeche','ConLeche.X64Words']]
for (_,r),command in zip(receipts,expected):assert r['command']==[str(prefix/'bin'/command[0]),*command[1:]]
assert 'version 9.2' in (receipts[0][0]/'command.log').read_text() and 'OCaml 5.4.1' in (receipts[0][0]/'command.log').read_text()
assert (receipts[1][0]/'command.log').read_text().strip()=='5.4.1'
assert (receipts[2][0]/'command.log').read_text().strip()==identity['runtime']['ROCQLIB']
assert (receipts[3][0]/'command.log').read_text().split()==['X64Words.v']
compile_attempt,compiler=receipts[5];audit_attempt,kernel=receipts[6]
assert compiler['inputs']=={str(BUILD/'X64Words.v'):source_hash} and compiler['outputs']=={str(BUILD/'X64Words.vo'):object_hash}
assert kernel['inputs']=={str(BUILD/'X64Words.v'):source_hash,str(BUILD/'X64Words.vo'):object_hash}
marker=json.loads((BUILD/'compiled/X64Words.json').read_text());assert marker['source_sha256']==source_hash and marker['object_sha256']==object_hash and marker['receipt']==str(compile_attempt/'receipt.json') and marker['receipt_sha256']==sha(compile_attempt/'receipt.json')
results=list(BUILD.glob('kernel-result-*.json'));assert len(results)==1
result=json.loads(results[0].read_text());assert result['receipt']==str(audit_attempt/'receipt.json') and result['receipt_sha256']==sha(audit_attempt/'receipt.json') and result['targets']==['X64Words'] and result['source_modules_built']==1 and result['recursive_kernel_checked'] and not result['proof_acceptance'] and not result['full_port_complete']
text=(audit_attempt/'command.log').read_text();assert text.count('CONTEXT SUMMARY')==1
categories=['Axioms:','Constants/Inductives relying on type-in-type:','Constants/Inductives relying on unsafe (co)fixpoints:','Inductives whose positivity is assumed:']
for category in categories:assert text.count(category)==1 and re.search(r'^\* '+re.escape(category)+r' <none>\s*$',text,re.M)
assert '* Theory: Set is predicative' in text and '* Theory: Rewrite rules are not allowed' in text
for p in [BUILD/'identity.json',BUILD/'source-plan.json',results[0],BUILD/'compiled/X64Words.json',BUILD/'coqdep.json',*BUILD.glob('dependency-adjacency-*.json')]:
 assert sha(p)==sha(ARCHIVE/p.relative_to(BUILD))
report={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'actual_fresh_X64Words_compilation_and_recursive_kernel_audit_independently_verified','source_sha256':source_hash,'object_sha256':object_hash,'actual_driver_sha256':identity['driver_sha256'],'actual_runner_sha256':identity['runner_sha256'],'latest_reviewed_driver_sha256':sha(ROOT/'verification/cloud/rocq_fresh.py'),'pilot_had_dependency_helper_identity_pin':False,'original_toolchain_inventory_entries_rechecked_unchanged':8047,'command_receipts_verified':7,'receipts_serial_nonoverlapping':True,'archive_raw_byte_copies_match':True,'kernel_command':kernel['command'],'kernel_seconds':kernel['elapsed_seconds'],'kernel_sampled_peak_group_rss_bytes':kernel['sampled_peak_group_rss_bytes'],'kernel_log_sha256':sha(audit_attempt/'command.log'),'assumption_categories':{c:'empty' for c in categories},'no_cgroup_OOM_counter_increment':True,'scope':'Fresh fixed-width word support module and its recursive dependencies; no pending-target or actual-artifact endpoint acceptance','review_launched_proof_tools':False,'accepted_count_change':0,'proof_acceptance':False,'full_port_complete':False}
(OUT/'review.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
