"""Read-only verification of exact4 warm attempt1 prelaunch stop; no retry."""
from pathlib import Path
import argparse,hashlib,json,subprocess,ast,re
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
P=L/'hol-native-checked-parts4-warm-proposal-v2.json';assert sha(P)=='7559faea29728ffdd4f2c51012f7db3c4e3dd7a9ef51af8717e4478963ee74dd';p=json.loads(P.read_text())
runner=Path(p['runner']);assert sha(runner)==p['runner_sha256']=='0cdde8bf094b3b0070ad93a22de3a41374b3331f7944c21f78b05440f2290fcf'
log=L/'hol-native-checked-parts4-warm-attempt1-stdoutstderr.log';assert sha(log)=='ac22006d8e25d7453df270ac71cec6cdf45b1939b40c3bca6ae1b574d441ff90'
s=log.read_text();assert 'line 89, in <module>' in s
sample=ast.literal_eval(re.search(r'^AssertionError: (\{[^\n]+\})$',s,re.M).group(1));assert sample==dict(actual_free_kib=3217536,pressure_free_percent=58)
assert sample['actual_free_kib']<p['limits']['prelaunch_free_kib']==6291456
text=runner.read_text();assert text.index('initial=host();assert')<text.index('Q.mkdir(parents=True)')<text.index("fd=os.open(OD/'queue'")
Q=Path(p['request_directory']);N=Path(p['new_session_directory']);O=Path(p['old_session_directory']);assert not Q.exists() and not N.exists() and not(O/'active.pid').exists()
r=subprocess.run([p['python'],p['old_idle_verifier'],'--checkpoint',p['old_checkpoint'],'--checkpoint-sha256',p['old_checkpoint_sha256']],check=True,capture_output=True,text=True,timeout=60);idle=json.loads(r.stdout)
assert idle['new_parent']==p['old_parent_identity'] and idle['baseline_units']==282 and idle['no_active_child']
raw=subprocess.check_output(['/bin/ps','-axo','pid=,command='],text=True,timeout=10);helpers=[]
for row in raw.splitlines():
 fields=row.strip().split(None,2)
 if len(fields)==3:
  argv=fields[2].split()
  # ps fields are PID, executable, followed by script and arguments.
  if argv and Path(argv[0]).resolve()==runner.resolve():helpers.append(row)
assert not helpers,helpers
assert not Q.exists() and not N.exists() and not(O/'active.pid').exists()
r=subprocess.run([p['python'],p['queue_boundary_verifier']],check=True,capture_output=True,text=True,timeout=120);endpoint=json.loads(r.stdout)
assert endpoint==json.loads((L/'hol-native-checked-parts56-endpoint-review-v1.json').read_text())
r=subprocess.run([p['python'],p['retained_parents_verifier']],check=True,capture_output=True,text=True,timeout=120);parents=json.loads(r.stdout)
assert parents==json.loads((L/'hol-native-checked-parts56-retained-parents-review-v1.json').read_text())
result={'status':'checked_parts4_warm_attempt1_prelaunch_stop_verified_no_request','proposal_sha256':sha(P),'runner_sha256':sha(runner),'reviewer_sha256':sha(__file__),'raw_stdoutstderr':str(log),'raw_stdoutstderr_sha256':sha(log),'authoritative_helper_admission_sample':sample,'limits':p['limits'],'external_prior_sample_not_substituted':True,'request_directory_absent':True,'new_session_directory_absent':True,'old_active_file_absent':True,'warm_helper_currently_absent':True,'helper_exit_code_reported_by_root':1,'helper_exit_provenance':'Root observed actual exit1 and reap; this read-only verifier independently checks current absence and untouched queue boundary.','old_endpoint_idle':idle,'unchanged_full_endpoint_sha256':sha(L/'hol-native-checked-parts56-endpoint-review-v1.json'),'all55_retained_parents_sha256':sha(L/'hol-native-checked-parts56-retained-parents-review-v1.json'),'all55_retained_parents':parents,'accepted_proof_exports':0,'new_parent_created':False,'retention':'All55 parents retained; no signal, FIFO, compiler, proof load, GC or restart in this verifier.','retry_authorized':False}
ap=argparse.ArgumentParser();ap.add_argument('--output');a=ap.parse_args();out=json.dumps(result,indent=2)+'\n'
if a.output:
 dst=Path(a.output);assert not dst.exists();dst.write_text(out)
print(out,end='')
