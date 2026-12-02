"""Read-only verification of exact56 warm attempt1 prelaunch stop; no retry."""
from pathlib import Path
import argparse,hashlib,json,subprocess,ast,re
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
P=L/'hol-native-checked-parts56-warm-proposal-v1.json';assert sha(P)=='5aa49ae14ee62f73f61bfb6f902d8e968208506f096e2391ec7ef21b6120dec2';p=json.loads(P.read_text())
runner=Path(p['runner']);assert sha(runner)==p['runner_sha256']=='da880344faed45ff49a921ba41c2abe651450b2a1c37b31037626cfaaacfcb38'
log=L/'hol-native-checked-parts56-warm-attempt1-stdoutstderr.log';assert sha(log)=='06098abae8947f91796d88fcf8715afee61d57d5f131ba0fd3aadd6487206357'
s=log.read_text();assert 'line 89, in <module>' in s
sample=ast.literal_eval(re.search(r'^AssertionError: (\{[^\n]+\})$',s,re.M).group(1));assert sample==dict(actual_free_kib=4857232,pressure_free_percent=74)
assert sample['actual_free_kib']<p['limits']['prelaunch_free_kib']==6291456
text=runner.read_text();assert text.index('initial=host();assert')<text.index('Q.mkdir(parents=True)')<text.index("fd=os.open(OD/'queue'")
Q=Path(p['request_directory']);N=Path(p['new_session_directory']);O=Path(p['old_session_directory']);assert not Q.exists() and not N.exists() and not(O/'active.pid').exists()
r=subprocess.run([p['python'],p['old_idle_verifier'],'--checkpoint',p['old_checkpoint'],'--checkpoint-sha256',p['old_checkpoint_sha256']],check=True,capture_output=True,text=True,timeout=60);idle=json.loads(r.stdout)
assert idle['new_parent']==p['old_parent_identity'] and idle['baseline_units']==223 and idle['no_active_child']
raw=subprocess.check_output(['/bin/ps','-axo','pid=,command='],text=True,timeout=10);helpers=[]
for row in raw.splitlines():
 fields=row.strip().split(None,2)
 if len(fields)==3:
  argv=fields[2].split()
  # ps fields are PID, executable, followed by script and arguments.
  if argv and Path(argv[0]).resolve()==runner.resolve():helpers.append(row)
assert not helpers,helpers
assert not Q.exists() and not N.exists() and not(O/'active.pid').exists()
result={'status':'checked_parts56_warm_attempt1_prelaunch_stop_verified_no_request','proposal_sha256':sha(P),'runner_sha256':sha(runner),'reviewer_sha256':sha(__file__),'raw_stdoutstderr':str(log),'raw_stdoutstderr_sha256':sha(log),'authoritative_helper_admission_sample':sample,'limits':p['limits'],'external_prior_sample_not_substituted':True,'request_directory_absent':True,'new_session_directory_absent':True,'old_active_file_absent':True,'warm_helper_currently_absent':True,'helper_exit_code_reported_by_root':1,'helper_exit_provenance':'Root observed actual exit1 and reap; this read-only verifier independently checks current absence and untouched queue boundary.','old_endpoint_idle':idle,'accepted_proof_exports':0,'new_parent_created':False,'retention':'All54 parents retained; no signal, FIFO, compiler, proof load, GC or restart in this verifier.','retry_authorized':False}
ap=argparse.ArgumentParser();ap.add_argument('--output');a=ap.parse_args();out=json.dumps(result,indent=2)+'\n'
if a.output:
 dst=Path(a.output);assert not dst.exists();dst.write_text(out)
print(out,end='')
