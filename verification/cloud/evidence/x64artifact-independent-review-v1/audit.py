"""Read-only source/receipt audit of the actual 54-module Linux artifact replay."""
from pathlib import Path
import datetime,hashlib,json,re
ROOT=Path(__file__).resolve().parents[4];BUILD=Path('/workspace/.proof-native/linux-x64artifact-v1');ARCHIVE=ROOT/'verification/cloud/evidence/x64artifact-v1';OUT=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
identity=json.loads((BUILD/'identity.json').read_text());plan=json.loads((BUILD/'source-plan.json').read_text());entries=plan['modules'];names=set(entries)
assert identity['driver_sha256']==sha(ROOT/'verification/cloud/rocq_fresh.py')=='b640fdbc3a6027ef85de1561dd918f8cf225321e6c39f4fd38bc48d046ce826f'
assert identity['runner_sha256']==sha(ROOT/'verification/cloud/linux_job.py')=='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'
assert identity['dependency_helper_sha256']==sha(ROOT/'verification/cloud/rocq_dependencies.py')=='e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c'
assert sha(BUILD/'source-plan.json')==identity['plan_sha256'];assert len(names)==54 and plan['targets']==['X64ArtifactAbi']
accepted=ROOT/'verification/x64/checker-typed-name-string-projection-checkpoint.json';assert sha(accepted)=='29e092855e613083e25bba4efc3be18712504b3565cddda538dd30a835b925b5'
cp=json.loads(accepted.read_text());pairs={**cp['dependencies'],**cp['targets']}
for name,e in entries.items():assert sha(BUILD/(name+'.v'))==sha(ROOT/e['path'])==e['sha256']==pairs[name]['source_sha256']
for path,digest in identity['source_provenance']['records'].items():assert sha(path)==digest
prefix=Path(identity['runtime']['ROCQLIB']).parents[1]
for path,digest in identity['library_sha256'].items():assert sha(prefix/path)==digest,path
assert len(identity['library_sha256'])==9733
for tool,digest in identity['tool_sha256'].items():assert sha(prefix/'bin'/tool)==digest
# Independent byte reconstruction of the Rocq literal inputs to the checked parser.
lines=[];chunk_numbers=[]
for source in sorted(BUILD.glob('X64Artifact[0-9]*.v')):
 for number,body in re.findall(r'Definition chunk([0-9]+)_source : list string := \[\n(.*?)\]\.\n',source.read_text(),re.S):
  chunk_numbers.append(int(number))
  for literal in body.split(';\n'):
   assert literal.startswith('  "') and literal.endswith('"'),repr(literal[:40])
   value=literal[3:-1];assert '"' not in value.replace('""','');lines.append(value.replace('""','"'))
assert chunk_numbers==list(range(453))
raw='\n'.join(lines).encode('ascii');artifact=ROOT/'con-agua-hol-light/artifact/checker.s'
assert raw==artifact.read_bytes() and sha(artifact)=='87089d5c952182bd43d0347dcf3876c0d722c35400468721f475b0737e783adf'
receipts=[];sample_count=0
for attempt in (BUILD/'evidence').iterdir():
 r=json.loads((attempt/'receipt.json').read_text());assert r['status']=='command_passed_not_proof_accepted' and r['exit_code']==0 and r['failure'] is None
 assert r['cwd']==str(BUILD) and r['runner_sha256']==identity['runner_sha256'] and not r['proof_acceptance'] and not r['full_port_complete']
 assert sha(r['executable']['path'])==r['executable']['sha256'] and str(Path(r['command'][0]).resolve())==r['executable']['path']
 for n,digest in r['evidence_files'].items():assert Path(n).name==n and sha(attempt/n)==digest
 request=json.loads((attempt/'request.json').read_text())
 for k in ['command','cwd','executable','inputs','expected_outputs','runner_sha256','policy']:assert r[k]==request[k]
 for path,digest in {**r['inputs'],**r['outputs']}.items():assert sha(path)==digest
 assert set(r['expected_outputs'])==set(r['outputs'])
 admission=json.loads((attempt/'admission.json').read_text());final=json.loads((attempt/'final-memory.json').read_text());policy=r['policy']
 assert admission['effective_headroom_bytes']>=policy['rss_cap_bytes']+policy['reserve_bytes']
 assert r['sampled_peak_group_rss_bytes']<=policy['rss_cap_bytes'] and r['minimum_headroom_bytes']>=policy['reserve_bytes']
 for before,after in zip(admission['cgroups'],final['cgroups']):
  assert before['path']==after['path']
  for k in ['oom','oom_kill']:assert after['events'].get(k,0)==before['events'].get(k,0)
 for line in (attempt/'samples.jsonl').read_text().splitlines():
  sample=json.loads(line);sample_count+=1
  assert sample['memory']['effective_headroom_bytes']>=policy['reserve_bytes']
  assert sum(p['rss_bytes'] for p in sample['members'])<=policy['rss_cap_bytes']
 for file in attempt.iterdir():assert sha(file)==sha(ARCHIVE/'commands'/attempt.name/file.name)
 receipts.append((attempt,r))
receipts.sort(key=lambda x:x[1]['started_utc']);assert len(receipts)==60
for (_,before),(_,after) in zip(receipts,receipts[1:]):assert before['finished_utc']<=after['started_utc']
assert [r['command'][1:] for _,r in receipts[:3]]==[['--version'],['-version'],['-where']]
sort_attempt,sort_receipt=receipts[3];adj_attempt,adj_receipt=receipts[4]
assert sort_receipt['command']==[str(prefix/'bin/coqdep'),'-sort','-R','.','ConLeche',*[n+'.v' for n in plan['order']]]
assert adj_receipt['command']==[str(prefix/'bin/coqdep'),'-R','.','ConLeche',*[n+'.v' for n in plan['order']]]
order=[Path(n).stem for n in (sort_attempt/'command.log').read_text().split()];assert len(order)==len(set(order))==54 and set(order)==names
seen=set()
for name in order:assert set(entries[name]['imports'])<=seen;seen.add(name)
actual_deps={}
for line in (adj_attempt/'command.log').read_text().splitlines():
 lhs,rhs=line.split(':',1);targets=[Path(t).stem for t in lhs.split() if t.endswith('.vo')]
 if not targets:continue
 assert len(targets)==1 and targets[0] not in actual_deps
 actual_deps[targets[0]]={Path(t).stem for t in rhs.split() if t.endswith('.vo')}
assert actual_deps=={n:set(e['imports']) for n,e in entries.items()}
for name,(attempt,r) in zip(order,receipts[5:-1]):
 assert r['command']==[str(prefix/'bin/coqc'),'-q','-R','.','ConLeche',name+'.v']
 expected_inputs=[BUILD/(name+'.v'),*[BUILD/(d+'.vo') for d in entries[name]['imports']]]
 assert r['inputs']=={str(p):sha(p) for p in expected_inputs} and r['outputs']=={str(BUILD/(name+'.vo')):sha(BUILD/(name+'.vo'))}
 m=json.loads((BUILD/'compiled'/(name+'.json')).read_text());assert m['source_sha256']==sha(BUILD/(name+'.v')) and m['object_sha256']==sha(BUILD/(name+'.vo')) and m['receipt']==str(attempt/'receipt.json') and m['receipt_sha256']==sha(attempt/'receipt.json')
attempt,kernel=receipts[-1];assert kernel['command']==[str(prefix/'bin/coqchk'),'-silent','-o','-R','.','ConLeche','ConLeche.X64ArtifactAbi']
assert kernel['inputs']=={str(BUILD/(n+ext)):sha(BUILD/(n+ext)) for n in order for ext in ['.v','.vo']}
results=list(BUILD.glob('kernel-result-*.json'));assert len(results)==1;result=json.loads(results[0].read_text())
assert result['receipt']==str(attempt/'receipt.json') and result['receipt_sha256']==sha(attempt/'receipt.json') and result['targets']==['X64ArtifactAbi'] and result['source_modules_built']==54 and result['recursive_kernel_checked'] and not result['proof_acceptance'] and not result['full_port_complete']
assert result['dependency_helper_sha256']==identity['dependency_helper_sha256']
log=(attempt/'command.log').read_text();assert log.count('CONTEXT SUMMARY')==1
categories=['Axioms:','Constants/Inductives relying on type-in-type:','Constants/Inductives relying on unsafe (co)fixpoints:','Inductives whose positivity is assumed:']
for c in categories:assert log.count(c)==1 and re.search(r'^\* '+re.escape(c)+r' <none>\s*$',log,re.M)
assert '* Theory: Set is predicative' in log and '* Theory: Rewrite rules are not allowed' in log
for p in [BUILD/'identity.json',BUILD/'source-plan.json',results[0],BUILD/'coqdep.json',*BUILD.glob('dependency-adjacency-*.json'),*(BUILD/'compiled').iterdir()]:assert sha(p)==sha(ARCHIVE/p.relative_to(BUILD))
report={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'actual_54_module_artifact_replay_and_recursive_kernel_check_independently_verified','actual_driver_sha256':identity['driver_sha256'],'actual_dependency_helper_sha256':identity['dependency_helper_sha256'],'toolchain_inventory_entries_rechecked_unchanged':9733,'fresh_source_objects_verified':54,'generated_source_modules':48,'original_source_modules':6,'assembly_sha256':sha(artifact),'assembly_bytes':len(raw),'assembly_source_lines':len(lines),'literal_chunks_independently_reconstructed':453,'command_receipts_verified':60,'resource_samples_verified':sample_count,'receipts_serial_nonoverlapping':True,'archive_raw_byte_copies_match':True,'kernel_command':kernel['command'],'kernel_child_exit_code':kernel['exit_code'],'kernel_seconds':kernel['elapsed_seconds'],'kernel_sampled_peak_group_rss_bytes':kernel['sampled_peak_group_rss_bytes'],'kernel_log_sha256':sha(attempt/'command.log'),'assumption_categories':{c:'empty' for c in categories},'outer_exec_terminal_status':'unavailable_after_cloud_reconnect; no exit code inferred','proved_scope':'All exact checker.s source lines parse under the Rocq parser; actual ca_start and ca_drv_decline blocks satisfy the small-region decline theorem under explicit Host layout/fetch and return-address premises.','not_proved':['instruction-byte/assembler/ISA correspondence','successful full checker execution','source-to-machine final verdict','full port completion'],'review_launched_proof_tools':False,'accepted_count_change':0,'proof_acceptance':False,'full_port_complete':False}
(OUT/'review.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
