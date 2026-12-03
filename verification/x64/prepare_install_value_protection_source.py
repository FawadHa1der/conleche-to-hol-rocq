from pathlib import Path
import hashlib,json,re,subprocess
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port');N=R.parent/'.proof-native'
def sha(p):
 with Path(p).open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
def imports(text):
 text=re.sub(r'\(\*.*?\*\)','',text,flags=re.S)
 return [n for group in re.findall(r'From\s+ConLeche\s+Require\s+(?:Import|Export)\s+([^.]*)\.',text)for n in group.split()]
priorpath=R/'verification/x64/checker-erec-record-fields-checkpoint.json'
assert sha(priorpath)=='2bf17f1637e940da82d1e485b02ee668d4560764265110b0750ded3bd1c53b98'
commit='d1518f10779ed3c566d885e0be6e441767f88ccf'
assert subprocess.check_output(['git','show',commit+':'+str(priorpath.relative_to(R))],cwd=R)==priorpath.read_bytes()
prior=json.loads(priorpath.read_text());pairs={**prior['dependencies'],**prior['targets']}
assert len(pairs)==5530 and not prior['audit_pending'] and not prior['full_port_complete']
stores={n:Path(s['directory'])for s in prior['canonical_object_stores']for n in s['pairs']};assert len(stores)==5530
names=['AguaLErecPreserved','AguaLErecProtectedIndex','AguaLErecProtection','AguaLErecProtectionCalls',
 'AguaCheckerErecProtection','AguaLInstallValueCode','AguaLInstallValueGuard','AguaLInstallValueEntry',
 'AguaLErecVgPool','AguaLInstallValueOwned','AguaCheckerInstallValueOwned']
D=N/'x64-install-value-protection-source';assert not D.exists();D.mkdir()
sources={};direct=set()
for n in names:
 source=(N/'x64-install-value-protection-generated'if n.startswith('AguaChecker')else R/'rocq')/(n+'.v')
 text=source.read_text();clean=re.sub(r'\(\*.*?\*\)','',text,flags=re.S)
 assert not re.search(r'\b(Admitted|admit|Axiom|Parameter|native_compute|unsafe)\b',clean),n
 im=imports(text)
 for x in im:
  if x in names:assert names.index(x)<names.index(n),(n,x)
  else:assert x in pairs,(n,x);direct.add(x)
 snapshot=D/(n+'.v');snapshot.write_bytes(source.read_bytes())
 sources[n]={'path':str(source),'sha256':sha(source),'snapshot':str(snapshot),'direct_ConLeche_imports':im,
  'provenance':'generated exact source binding/static closure or actual installer instantiation'if n.startswith('AguaChecker')else'manual source-semantic proof draft','compiled':False}
closure={};todo=list(direct)
while todo:
 n=todo.pop()
 if n in closure:continue
 folder=stores[n];pair=pairs[n]
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(folder/(n+ext))==pair[key],n
 dependencies=imports((folder/(n+'.v')).read_text());closure[n]={'directory':str(folder),'pair':pair,'imports':dependencies}
 for x in dependencies:assert x in pairs,(n,x);todo.append(x)
gens={str(R/'verification/x64'/g):sha(R/'verification/x64'/g)for g in ['erec_install_frame_checker.py','install_value_owned_checker.py']}
support={str(R/'verification/x64'/g):sha(R/'verification/x64'/g)for g in ['erec_install_frame_scan.py','embed_checker.py','grow_clear_checker.py']}
upstream=R.parent/'upstream-con-agua/ConAgua/Arena/DeclStep.lean'
scan=Path('/tmp/x64-erec-install-frame-source-scan.json')
proposal={'status':'source-only proposal; no compiler or independent audit launched',
 'prior_checkpoint':str(priorpath),'prior_checkpoint_sha256':sha(priorpath),'prior_saved_commit':commit,
 'prior_pairs':5530,'fresh_target_count':len(names),'new_imports':0,'ordered_targets':names,'sources':sources,
 'generators':gens,'generator_support_files':support,
 'generated_targets':{'erec_install_frame_checker.py':['AguaCheckerErecProtection'],'install_value_owned_checker.py':['AguaCheckerInstallValueOwned']},
 'upstream_decl_step':str(upstream),'upstream_decl_step_sha256':sha(upstream),
 'upstream_ranges':{'erec_ci':[69,90],'erec_vg':[92,104],'install_value':[225,242]},
 'original_functions':{'install_value':806,'erec_ci':473,'erec_vg':481},
 'source_scan':str(scan),'source_scan_sha256':sha(scan),'source_scan_status':'Untrusted source analysis only; generated full programCheck theorem must be kernel checked',
 'protected_projections':['words (tier0 136)','readWord (tier0 1) (W 129)'],
 'selected_call_roots':['install_header','install_value_guards','env_push'],'selected_call_closure_size':106,
 'index_conditions':'CTL writes use a literal other than 129 or a constant below128 plus a one-bit mask; all St32T writes to CTL are rejected; env_push CTL128 remains permitted.',
 'artifact_program':str(R/'con-agua-hol-light/artifact/staged/checker.prog'),
 'artifact_program_sha256':sha(R/'con-agua-hol-light/artifact/staged/checker.prog'),
 'direct_prior_imports':sorted(direct),'exact_prior_import_closure':closure,
 'accepted_lookup_providers':['AguaCheckerErecCi','AguaCheckerErecVg','AguaCheckerErecAlloc','AguaCheckerDlpCopy','AguaCheckerSourcePart025','AguaCheckerSourceProgram'],
 'scope':'Prove exact EREC array and CTL129 preservation through the complete actual header/value-guard/environment call closure using a sound AST effect checker and its computed original-program binding. Recover CI/header/optional guard/env-push/VG invocations from successful actual install_value execution. Derive VG old-record ownership from CI final frontier plus those exact frames, then apply sequential write/readback semantics. The concrete generated consumer supplies all lookup and static-closure premises; no separate nested call success, callee correctness, PoolSmall or Owned premise is supplied. This remains AguaL source semantics.',
 'fresh_execution_premises':['ABI table checked','actual successful prefix invocation from initialized heap with mode global','actual successful original install_value invocation'],
 'remaining_obligations':['Relate installed record fields to source constant/declaration denotation and integrate the actual install_step_go return branches and whole installation fold.','Construct sufficient fuel and bounds for total successful execution; actual prefix and installer success remain explicit.','Prove complete compiler/ABI/ISA/native artifact correspondence and final full recursive audit.'],
 'full_port_complete':False}
path=Path('/tmp/x64-install-value-protection-source-proposal.json');assert not path.exists();path.write_text(json.dumps(proposal,indent=2)+'\n')
print(json.dumps({'proposal':str(path),'sha256':sha(path),'fresh_targets':len(names),'manual_sources':9,'generated_sources':2,
 'source_lines':sum(len(Path(v['path']).read_text().splitlines())for v in sources.values()),'direct_prior_imports':len(direct),'closure_pairs':len(closure),'new_imports':0},indent=2))
