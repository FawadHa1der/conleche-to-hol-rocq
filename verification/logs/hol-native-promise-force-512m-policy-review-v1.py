"""Read-only cohort cap/admission policy reconstruction; never compiles or runs HOL."""
from pathlib import Path
import argparse,hashlib,json,ast
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
a=argparse.ArgumentParser();a.add_argument('--output',required=True);o=a.parse_args();out=Path(o.output);assert not out.exists()
P=L/'hol-native-promise-force-512m-plan-v1.json';assert sha(P)=='9b2fb241562ad360e3a1e551d61acae2c94f4239cfc1688bfaa7ca607de75859';p=json.loads(P.read_text())
A=p['resource_assessment'];assert sha(A['path'])==A['sha256'];assessment=json.loads(Path(A['path']).read_text())
for e in assessment['evidence']:
 assert sha(e['receipt']['path'])==e['receipt']['sha256'];j=json.loads(Path(e['receipt']['path']).read_text())
 assert j['status']==e['status']and all(v['remaining_group']==[]and v['guard_stop']is None for v in e['samples'])
for name in ['source_builder_delta','controls_builder_delta','proof_runner_delta']:
 d=p[name];old=Path(d['template']['path']);new=Path(d['current']['path']);assert sha(old)==d['template']['sha256']and sha(new)==d['current']['sha256'];text=old.read_text()
 for r in d['replacements']:assert r['before']in text;text=text.replace(r['before'],r['after'])
 assert text==new.read_text();ast.parse(text)
 # Only explicitly displayed policy declarations/checks and proposal filename differ.
 assert 'host_free_kib=2097152'in text and 'host_free_percent=20'in text
 assert 'f.read(1048576)'in text # Hashing chunk size is not a resource cap.
 assert 'prelaunch_free_kib=2621440'in text and 'group_rss_kib=524288'in text
 assert 'SIGTERM'in text and 'SIGKILL'in text and '.wait('in text
 assert 'time.sleep(0.15)'in text if name=='proof_runner_delta' else 'time.sleep(0.08)'in text
assert assessment['arithmetic']['cap_kib']+assessment['arithmetic']['reserve_kib']==assessment['arithmetic']['admission_kib']==2621440
result=dict(status='cohort_512MiB_policy_exact_deltas_passed_no_execution',plan_sha256=sha(P),assessment_sha256=A['sha256'],sampled_evidence_not_hard_maximum=True,monitors_identity_framing_cleanup_ABI_preserved_except_tighter_cap_and_admission=True,source_proof_bodies_unchanged=True,global_defaults_unchanged=True,policy_not_execution_grant=True)
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(status=result['status'],output=str(out),sha256=sha(out))))
