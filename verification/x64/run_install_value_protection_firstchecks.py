from pathlib import Path
import argparse, hashlib, json, re, subprocess, time
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port');N=R.parent/'.proof-native'
def sha(p):
    with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def statements(s):return re.sub(r'\bProof\.(.*?)\bQed\.', 'Proof. <preserved-statement-proof> Qed.',s,flags=re.S)
parser=argparse.ArgumentParser();parser.add_argument('attempt',type=int);parser.add_argument('modules',nargs='+');args=parser.parse_args();assert 1<=args.attempt<=12,'root extended ordinary proof-only development through helper12; compiler guards unchanged'
plan=Path('/tmp/x64-install-value-protection-firstcheck-source-plan.json');assert sha(plan)=='00ee5ebff1e51914c4898a7d5e46033f8d0d0a9a104ebc1ef6e28d6006512c17'
p=json.loads(plan.read_text());assert sha(p['helper'])==p['helper_sha256']=='46603b7c342a1043ae7148d650f09744b69b6157ee3718b02292c5bfee7fe9e6'
assert sha(p['proposal'])==p['proposal_sha256']=='1e70c29bd15db2b0d71ba5860f5475ed7f35ac9c2ee99b365c56726b4ae7fe07'
review=Path('/tmp/x64-install-value-protection-firstcheck-root-review.json');assert sha(review)=='cfb3f43d8fef3fc8d139fd2f95bb72393fe15a0a2481447725a56543ba201470'
assert all(n in p['modules'] for n in args.modules) and len(set(args.modules))==len(args.modules)
assert sorted(args.modules,key=p['modules'].index)==args.modules
current={}
for name,path in p['sources'].items():
    src=Path(path);original=Path(p['snapshot'])/(name+'.v');assert sha(original)==p['source_hashes'][name]
    current_text=src.read_text()
    if name=='AguaLErecProtection':
        repair=Path('/tmp/x64-install-value-protection-integer-annotation-repair.json')
        assert sha(repair)=='ac620edb23869c3458c3b1d300dc32ba3f326c7e5d2eec49d1d49b0782e52f82'
        annotation=json.loads(repair.read_text());before,after=annotation['exact_replacement']
        assert current_text.count(after)==1
        current_text=current_text.replace(after,before)
        import_repair=Path('/tmp/x64-install-value-protection-standard-integer-import-repair.json')
        assert sha(import_repair)=='6ec40dc0e9ed56468b5693b5d76d515f30a3bf02652a7f2d1976d42fdda56900'
        import_packet=json.loads(import_repair.read_text());old_import,new_import=import_packet['exact_replacement']
        assert current_text.count(new_import)==1
        current_text=current_text.replace(new_import,old_import)
    assert statements(current_text)==statements(original.read_text()),('statement/definition changed',name)
    assert not re.search(r'\b(?:Admitted|admit|Axiom|Parameter|Unsafe|Unset Guard Checking|Unset Positivity Checking)\b',src.read_text())
    current[name]=sha(src)
directory=N/'x64-install-value-protection-firstchecks';directory.mkdir(exist_ok=True)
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
    'statements_definitions_imports_preserved_after_approved_elaboration_normalization':True,
    'approved_annotation_packet_sha256':'ac620edb23869c3458c3b1d300dc32ba3f326c7e5d2eec49d1d49b0782e52f82',
    'approved_standard_integer_import_packet_sha256':'6ec40dc0e9ed56468b5693b5d76d515f30a3bf02652a7f2d1976d42fdda56900',
    'log':str(log),'log_sha256':sha(log),'scope':'Firstchecks only; no independent kernel acceptance.'}
receipt.write_text(json.dumps(record,indent=2)+'\n')
print('FIRSTCHECK_HELPER_ACTUAL_EXIT_REAP',code,flush=True);print('RECEIPT',str(receipt),sha(receipt),flush=True)
print(log.read_text()[-5500:],flush=True);raise SystemExit(code)
