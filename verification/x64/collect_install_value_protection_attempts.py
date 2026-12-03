from pathlib import Path
import argparse,hashlib,json
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port');N=R.parent/'.proof-native'
PLAN=Path('/tmp/x64-install-value-protection-firstcheck-source-plan.json')
def sha(p):
 with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def contents(path):return {'path':str(path),'sha256':sha(path),'raw_text':path.read_text()}
a=argparse.ArgumentParser();a.add_argument('--output',type=Path,required=True);args=a.parse_args();assert not args.output.exists()
p=json.loads(PLAN.read_text());logs=N/'x64-install-value-protection-firstchecks';attempts=[];observations=[];successes={}
for name in p['modules']:
 for path in sorted(logs.glob(name+'-attempt*.json')):
  r=json.loads(path.read_text());stem=path.with_suffix('');source=stem.with_suffix('.v');log=stem.with_suffix('.log')
  assert r['module']==name and sha(source)==r['source_sha256'] and sha(log)==r['log_sha256']
  assert r['guards']==p['resource_guards']
  attempts.append({'module':name,'receipt':contents(path),'source':contents(source),'log':contents(log)})
  if r['exit_code']==0 and r['resource_stop'] is None and r['monitor_error'] is None:
   assert name not in successes
   for suffix,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(N/'x64-install-value-protection-work'/(name+suffix))==r[key]
   successes[name]={'source_sha256':r['source_sha256'],'object_sha256':r['object_sha256'],'receipt_sha256':sha(path),'receipt':str(path)}
 for path in sorted((logs/'prelaunch-observations').glob(name+'-sample*.json')):
  obs=json.loads(path.read_text());assert obs['module']==name and obs['helper_sha256']==p['helper_sha256'] and obs['unchanged_limits']==p['resource_guards'];observations.append(contents(path))
records=[json.loads(x['receipt']['raw_text'])for x in attempts]
admitted=[json.loads(x['raw_text'])for x in observations if json.loads(x['raw_text'])['captured_free_meets_floor'] and json.loads(x['raw_text'])['captured_percentage_meets_floor']]
assert sorted((x['module'],x['source_sha256'])for x in records)==sorted((x['module'],x['source_sha256'])for x in admitted)
helper_receipts=[contents(x)for x in sorted(logs.glob('helper-attempt*.json'))]
for x in helper_receipts:
 r=json.loads(x['raw_text']);assert r['actual_wait_completed'] and sha(r['log'])==r['log_sha256']
report={'scope':'Immutable firstcheck evidence; no independent kernel acceptance','source_plan':contents(PLAN),'driver':contents(Path(p['helper'])),'original_proposal':contents(Path(p['proposal'])),'attempt_count':len(attempts),'successful_target_count':len(successes),'ordinary_failures':sum(r['exit_code']!=0 and r['resource_stop'] is None and r['monitor_error'] is None for r in records),'resource_or_monitor_stops':sum(r['resource_stop'] is not None or r['monitor_error'] is not None for r in records),'raw_sample_count':len(observations),'no_launch_samples':len(observations)-len(admitted),'attempts':attempts,'observations':observations,'successful_targets':successes,'pending_targets':[x for x in p['modules']if x not in successes],'helper_receipts':helper_receipts,'full_port_complete':False}
args.output.write_text(json.dumps(report,indent=2)+'\n');print('ARCHIVED',report['attempt_count'],'attempts',report['successful_target_count'],'passed',report['ordinary_failures'],'ordinary failures',sha(args.output))
