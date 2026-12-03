from pathlib import Path
import argparse, hashlib, json, re, subprocess, time
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port');N=R.parent/'.proof-native'
def sha(p):
    with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def statements(s):return re.sub(r'\bProof\.(.*?)\bQed\.', 'Proof. <preserved-statement-proof> Qed.',s,flags=re.S)
parser=argparse.ArgumentParser();parser.add_argument('attempt',type=int);parser.add_argument('modules',nargs='+');args=parser.parse_args();assert 5<=args.attempt<=6,'root grant: two remaining invocations with reviewed tighter cohort cap; all other guards unchanged'
plan=Path('/tmp/x64-install-return-records-firstcheck-source-plan.json');assert sha(plan)=='93353398cd909748e415e2a9d8512894093ad93661c186f4a13a0ae2ddabcb74'
p=json.loads(plan.read_text());assert sha(p['helper'])==p['helper_sha256']=='1434bce4a6126a1675d77186dccbff2e55953557e5763d1939ff6da6aeb6661e'
assert sha(p['proposal'])==p['proposal_sha256']=='46b8b716af1ce6f900d373a5365f555c5285be955f7c77ce3bc837f18ee0a85c'
review=Path('/tmp/x64-install-return-records-firstcheck-root-review.json');assert sha(review)=='e115bc55aabd0d64397032d858753b68e1e33288ee9472dad664b02426fca27a'
cap_path=Path('/tmp/x64-install-return-records-512m-proposal.json');assert sha(cap_path)=='b4bda8330957ee86c5caa7b67b17754dc493b9945dd5ea74d28086d51a6fb5d4'
cap=json.loads(cap_path.read_text());assert sha(cap['prospective_helper'])==cap['prospective_helper_sha256']=='8d1325d15432f0aea4f94a094e25fafd19969f40429926bec7cfef3f19e6aeb4'
review=Path('/tmp/x64-install-return-records-512m-root-review.json');assert sha(review)=='193b318fae8ae389de56682e55e585fdbca99fdd9da0614f85a9bd8fb1ba63f8'
assert set(args.modules)<=set(cap['pending_modules'])
p=dict(p,helper=cap['prospective_helper'],helper_sha256=cap['prospective_helper_sha256'],proposal=str(cap_path),proposal_sha256=sha(cap_path))
assert all(n in p['modules'] for n in args.modules) and len(set(args.modules))==len(args.modules)
assert sorted(args.modules,key=p['modules'].index)==args.modules
current={}
for name,path in p['sources'].items():
    src=Path(path);original=Path(p['snapshot'])/(name+'.v');assert sha(original)==p['source_hashes'][name]
    current_text=src.read_text()
    assert statements(current_text)==statements(original.read_text()),('statement/definition changed',name)
    assert not re.search(r'\b(?:Admitted|admit|Axiom|Parameter|Unsafe|Unset Guard Checking|Unset Positivity Checking)\b',src.read_text())
    current[name]=sha(src)
directory=N/'x64-install-return-records-firstchecks';directory.mkdir(exist_ok=True)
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
    'cohort_guard_proposal_sha256':sha(cap_path),'guards':cap['prospective_guards'],'helper_sha256':p['helper_sha256'],'helper_pid':child.pid,'exit_code':code,'actual_wait_completed':True,
    'started_unix':start,'finished_unix':time.time(),'current_source_hashes':current,'reused_successful_pairs':passed,
    'statements_definitions_imports_byte_preserved':True,
    'log':str(log),'log_sha256':sha(log),'scope':'Firstchecks only; no independent kernel acceptance.'}
receipt.write_text(json.dumps(record,indent=2)+'\n')
print('FIRSTCHECK_HELPER_ACTUAL_EXIT_REAP',code,flush=True);print('RECEIPT',str(receipt),sha(receipt),flush=True)
print(log.read_text()[-5500:],flush=True);raise SystemExit(code)
