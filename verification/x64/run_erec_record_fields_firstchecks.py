from pathlib import Path
import argparse, hashlib, json, re, subprocess, time
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port');N=R.parent/'.proof-native'
def sha(p):
    with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def statements(s):return re.sub(r'\bProof\.(.*?)\bQed\.', 'Proof. <preserved-statement-proof> Qed.',s,flags=re.S)
parser=argparse.ArgumentParser();parser.add_argument('attempt',type=int);parser.add_argument('modules',nargs='+');args=parser.parse_args();assert 1<=args.attempt<=4,'only initial plus three ordinary repairs authorized'
plan=Path('/tmp/x64-erec-record-fields-firstcheck-source-plan.json');assert sha(plan)=='67b60480b8f86f42527fe2fa9e8c51a0d149df79ddcb164fef542e5b2f232644'
p=json.loads(plan.read_text());assert sha(p['helper'])==p['helper_sha256']=='d2431c84f699455cdbc2293e6dd87066aa59b290ecb14ebca016ffe9378f4110'
assert sha(p['proposal'])==p['proposal_sha256']=='58b2f80e574fb9762d2dfc1772327250af598f34605bab266ef5c6609f4ed84e'
review=Path('/tmp/x64-erec-record-fields-firstcheck-root-review.json');assert sha(review)=='484c9e191be61d1c071277b058e2db97a5d177ce3fab7ce012a5679387f38cdc'
assert all(n in p['modules'] for n in args.modules) and len(set(args.modules))==len(args.modules)
assert sorted(args.modules,key=p['modules'].index)==args.modules
current={}
for name,path in p['sources'].items():
    src=Path(path);original=Path(p['snapshot'])/(name+'.v');assert sha(original)==p['source_hashes'][name]
    assert statements(src.read_text())==statements(original.read_text()),('statement/definition changed',name)
    assert not re.search(r'\b(?:Admitted|admit|Axiom|Parameter|Unsafe|Unset Guard Checking|Unset Positivity Checking)\b',src.read_text())
    current[name]=sha(src)
directory=N/'x64-erec-record-fields-firstchecks';directory.mkdir(exist_ok=True)
passed={}
for f in directory.glob('Agua*-attempt*.json'):
    q=json.loads(f.read_text())
    if q['exit_code']==0 and q['resource_stop'] is None and q['monitor_error'] is None:
        name=q['module'];assert name not in passed;passed[name]={'source_sha256':q['source_sha256'],'object_sha256':q['object_sha256'],'receipt':str(f),'receipt_sha256':sha(f)}
        for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(Path(p['work_directory'])/(name+ext))==q[key]
        assert current[name]==q['source_sha256']
assert not set(passed).intersection(args.modules),'do not rebuild passed targets'
log=directory/f'helper-attempt{args.attempt:02d}.log';receipt=directory/f'helper-attempt{args.attempt:02d}.json'
assert not log.exists() and not receipt.exists();command=['python3',p['helper'],'--compile',*args.modules];start=time.time()
with log.open('x') as out:
    child=subprocess.Popen(command,cwd=R,stdout=out,stderr=subprocess.STDOUT)
    print('FIRSTCHECK_HELPER_PID',child.pid,flush=True)
    try:code=child.wait()
    finally:
        if child.poll() is None:child.terminate();child.wait()
record={'command':command,'source_plan_sha256':sha(plan),'proposal_sha256':p['proposal_sha256'],'root_review_sha256':sha(review),
    'helper_sha256':p['helper_sha256'],'helper_pid':child.pid,'exit_code':code,'actual_wait_completed':True,
    'started_unix':start,'finished_unix':time.time(),'current_source_hashes':current,'reused_successful_pairs':passed,
    'statement_and_definition_bytes_unchanged':True,'log':str(log),'log_sha256':sha(log),'scope':'Firstchecks only; no independent kernel acceptance.'}
receipt.write_text(json.dumps(record,indent=2)+'\n')
print('FIRSTCHECK_HELPER_ACTUAL_EXIT_REAP',code,flush=True);print('RECEIPT',str(receipt),sha(receipt),flush=True)
print(log.read_text()[-5500:],flush=True);raise SystemExit(code)
