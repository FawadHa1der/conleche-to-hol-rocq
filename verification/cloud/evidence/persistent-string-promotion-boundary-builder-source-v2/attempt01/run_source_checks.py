"""Serial source-only component regression driver; no operational proof inputs."""
import hashlib,json,re,subprocess,sys
from pathlib import Path

HERE=Path(__file__).resolve().parent
if len(sys.argv)!=2 or re.fullmatch(r'attempt[0-9]{2}',sys.argv[1])is None:
 raise SystemExit('one fresh attemptNN source-evidence directory required')
out=HERE/sys.argv[1];out.mkdir()
tests=['test_memory_and_parts.py','test_issuance.py','test_portable_reports.py','test_portable_outer.py','test_precommand_controls.py']
names=['materialize_boundary.py','run_source_checks.py',*tests]
pins={}
for name in names:
 raw=(HERE/name).read_bytes();(out/name).write_bytes(raw);pins[name]=hashlib.sha256(raw).hexdigest()
results=[]
for name in tests:
 argv=[sys.executable,'-I','-B',str(HERE/name)]
 result=subprocess.run(argv,capture_output=True)
 for suffix,raw in [('stdout',result.stdout),('stderr',result.stderr)]:
  (out/(name+'.'+suffix)).write_bytes(raw)
 row={'argv':argv,'exit_code':result.returncode,
  'stdout_sha256':hashlib.sha256(result.stdout).hexdigest(),'stderr_sha256':hashlib.sha256(result.stderr).hexdigest()}
 if result.returncode==0:
  report=json.loads(result.stdout);row.update(check_count=report['check_count'],all_passed=report['all_passed'])
 results.append(row)
unchanged=all(hashlib.sha256((HERE/name).read_bytes()).hexdigest()==pin for name,pin in pins.items())
passed=unchanged and all(r['exit_code']==0 and r.get('all_passed')is True for r in results)
report={'schema':'persistent_string_promotion_boundary_serial_source_checks_v1','input_pins':pins,'results':results,
 'source_files_unchanged':unchanged,'all_passed':passed,'source_only':True,'actual_inputs_accessed':False,
 'actual_boundary_validated':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
(out/'source-checks.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({'all_passed':passed,'counts':[r.get('check_count')for r in results],
 'total':sum(r.get('check_count',0)for r in results),'source_sha256':pins['materialize_boundary.py'],
 'actual_boundary_validated':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
raise SystemExit(0 if passed else 1)
