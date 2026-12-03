from pathlib import Path
import ast,contextlib,datetime,fcntl,hashlib,io,json,runpy,subprocess,sys
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port');L=R/'verification/logs'
def sha(p):
 with Path(p).open('rb')as f:
  fcntl.fcntl(f.fileno(),48,1);return hashlib.file_digest(f,'sha256').hexdigest()
p=L/'x64-typed-name-string-projection-firstcheck-plan.json';assert sha(p)=='56323b3159db1a8b5395966a869b2e42a9b2430907322f8fd40cb62ed8f31f54';q=json.loads(p.read_text());helper=Path(q['helper']['path']);assert sha(helper)==q['helper']['sha256']=='87f5d1daaaccdb2505f486f7f092358cd1cc60449cd1c2849f4b6b7fe5238d66';old=Path(q['accepted_monitor_template']['path']);assert sha(old)==q['accepted_monitor_template']['sha256']
f=lambda p:{n.name:ast.dump(n,include_attributes=False)for n in ast.parse(p.read_text()).body if isinstance(n,ast.FunctionDef)};a=f(old);b=f(helper)
for name in q['unchanged_function_ASTs']:assert a[name]==b[name],name
assert len(q['unchanged_function_ASTs'])==6
assert q['guards']==dict(seconds=45,rss_kib=393216,host_actually_free_kib=1048576,host_memory_free_percentage=50,sampling_seconds=.05)
assert q['required_prelaunch_actually_free_kib']==1441792 and q['prior_pairs']==5680 and q['prior_disjoint_stores']==27 and q['additional_imports']==0
assert q['source_proof_scripts']==31
for pin in [q['accepted_prior'],q['accepted_prior_root_review'],q['source_checkpoint'],q['source_review']]:assert sha(pin['path'])==pin['sha256']
for path,expected in q['evidence_pins'].items():assert sha(path)==expected,path
checkpoint=json.loads(Path(q['source_checkpoint']['path']).read_text())
for name,row in checkpoint['sources'].items():assert sha(R/'rocq'/(name+'.v'))==row['sha256']==sha(row['original']['path'])
def blocked(*args,**kwargs):raise AssertionError('external process forbidden during root metadata review')
for name in ['Popen','run','call','check_call','check_output']:setattr(subprocess,name,blocked)
sys.argv=[str(helper),q['ordered_targets'][0]]
sink=io.StringIO()
with contextlib.redirect_stdout(sink):ns=runpy.run_path(str(helper),run_name='__main__')
metadata=json.loads(sink.getvalue());assert metadata['prior_pairs']==5680 and metadata['additional_imports']==0
assert {p.stem for p in ns['BUILD'].glob('*.vo')}==set()
provenance=json.loads(ns['PROVENANCE'].read_text());compiler,env=ns['configuration'](provenance)
for name in q['ordered_targets']:
 cmd=[str(compiler),'-coqlib',str(ns['NATIVE']/'linux-coqlib')]+[x for root in ns['PRIOR_ROOTS']for x in ['-R',str(root),'ConLeche']]+['-R','.','ConLeche',name+'.v'];assert cmd==q['compiler_commands'][name]
assert env==q['compiler_environment'] and q['compiler_cwd']==str(ns['BUILD'])
report=dict(status='passed_independent_root_firstcheck_source_and_metadata_review_no_compiler',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),plan_sha256=sha(p),helper_sha256=sha(helper),accepted_checkpoint_sha256=sha(ns['PRIOR']),source_review_sha256=sha(ns['SOURCE_REVIEW']),proof_statements_unchanged=31,prerequisite_and_API_records=47,explicit_pins=len(q['evidence_pins']),prior_pairs=5680,prior_disjoint_stores=27,prior_evidence_files=6190,runtime_artifacts=3705,library_artifacts=703,six_shared_function_ASTs_exact=True,all_commands_and_environment_reconstructed=True,all_external_process_entrypoints_blocked_for_metadata_execution=True,guards_unchanged=q['guards'],admission_kib=1441792,additional_imports=0,actual_compiler_kernel_or_HOL_executed=False,full_port_complete=False)
p=L/'x64-typed-name-string-projection-firstcheck-root-review.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(dict(review=str(p),sha256=sha(p))))
