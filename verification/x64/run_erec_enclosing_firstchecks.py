from pathlib import Path
import argparse, hashlib, json, re, subprocess, time
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port');N=R.parent/'.proof-native'
def sha(p):
    with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def statements(s):return re.sub(r'\bProof\.(.*?)\bQed\.', 'Proof. <preserved-statement-proof> Qed.',s,flags=re.S)
parser=argparse.ArgumentParser();parser.add_argument('attempt',type=int);parser.add_argument('modules',nargs='+');args=parser.parse_args();assert 1<=args.attempt<=3,'only initial plus two ordinary repairs authorized'
plan=Path('/tmp/x64-erec-enclosing-firstcheck-source-plan.json');assert sha(plan)=='e270dbb2a83689684cbe080d0bfa093a4805590f4a21c7690f8a26bbf8fafaf8'
p=json.loads(plan.read_text());assert sha(p['helper'])==p['helper_sha256']=='8a1bd0001ed5c0f51c81398fc5cf67ec5b5c6a2f7176fb355373f9e99e68e0f5'
assert sha(p['proposal'])==p['proposal_sha256']=='b32588166fb25829ba6eda880f2c255ef71f1a11fe0f9bd2b409c0e5ead909bf'
review=Path('/tmp/x64-erec-enclosing-firstcheck-root-review.json');assert sha(review)=='3128b630d24a2b2c16450e39ade45815b4fb67e0bdc48f3461fd7d78ba2e8f2f'
assert all(n in p['modules'] for n in args.modules) and len(set(args.modules))==len(args.modules)
assert sorted(args.modules,key=p['modules'].index)==args.modules
current={}
for name,path in p['sources'].items():
    src=Path(path);original=Path(p['snapshot'])/(name+'.v');assert sha(original)==p['source_hashes'][name]
    assert statements(src.read_text())==statements(original.read_text()),('statement/definition changed',name)
    assert not re.search(r'\b(?:Admitted|admit|Axiom|Parameter|Unsafe|Unset Guard Checking|Unset Positivity Checking)\b',src.read_text())
    current[name]=sha(src)
directory=N/'x64-erec-enclosing-firstchecks';directory.mkdir(exist_ok=True)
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
