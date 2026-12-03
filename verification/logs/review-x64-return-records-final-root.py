from pathlib import Path
import hashlib,json,re,difflib
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port')
W=R.parent
P=Path('/tmp/x64-install-return-records-final-firstchecks.json')
def sha(p):
    with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
assert sha(P)=='b062c1556a77ace4ffcb44a7293fa5ef3e709bd378d580ae1a4d46e7d679dd47'
p=json.loads(P.read_text())
plan=json.loads(Path('/tmp/x64-install-return-records-firstcheck-source-plan.json').read_text())
base=dict(seconds=45,rss_kib=1258291,host_actually_free_kib=2097152,host_memory_free_percentage=20,sampling_seconds=.05)
lower=dict(base,rss_kib=524288)
changed=[];delta='';passes=0;failures=0
for name in plan['modules']:
    original=Path(plan['snapshot'])/(name+'.v');current=Path(plan['sources'][name])
    assert sha(original)==plan['source_hashes'][name]
    a=original.read_text();b=current.read_text()
    mask=lambda s:re.sub(r'\bProof\.(.*?)\bQed\.','Proof. <body> Qed.',s,flags=re.S)
    assert mask(a)==mask(b),name
    if a!=b:changed.append(name)
    delta+=''.join(difflib.unified_diff(a.splitlines(True),b.splitlines(True),fromfile=str(original),tofile=str(current)))
    pair=p['successful_pairs'][name];receipt=Path(pair['receipt']);assert sha(receipt)==pair['receipt_sha256']
    raw=json.loads(receipt.read_text());assert raw['exit_code']==0 and not raw['resource_stop'] and raw['monitor_error'] is None
    for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:
        assert sha(Path(plan['work_directory'])/(name+ext))==pair[key]==raw[key]
    assert sha(current)==pair['source_sha256']
assert changed==['AguaLErecStoredFields','AguaLInstallDispatchRecords','AguaLInstallStepGoRecords']
assert Path(p['final_source_diff']).read_text()==delta
assert sha(p['final_source_diff'])==p['final_source_diff_sha256']=='a15d104162a4e6a179abd24cd39d5eb7c4c66b8e30811e341291e3a494db42d9'
for path,row in p['attempts'].items():
    f=Path(path);assert sha(f)==row['sha256'];raw=json.loads(f.read_text())
    assert all(raw[k]==v for k,v in row.items() if k!='sha256')
    assert raw['guards'] in [base,lower] and not raw['resource_stop'] and raw['monitor_error'] is None
    assert sha(f.with_suffix('.v'))==raw['source_sha256']
    assert sha(f.with_suffix('.log'))==raw['log_sha256']
    text=f.with_suffix('.log').read_text()
    assert 'RESOURCE STOP' not in text and 'MONITOR ERROR' not in text
    if raw['exit_code']==0:
        passes+=1;assert 'Closed under the global context' in text and '\nError:' not in text
    else:failures+=1;assert raw['exit_code']==1 and '\nError:' in text
assert (len(p['attempts']),passes,failures,len(p['observations']),len(p['terminal_helpers']))==(12,8,4,13,6)
for path,h in p['observations'].items():assert sha(path)==h
for pid,path,h in p['terminal_helpers']:
    assert sha(path)==h;raw=json.loads(Path(path).read_text());assert raw['helper_pid']==pid and raw['actual_wait_completed']
    assert sha(raw['log'])==raw['log_sha256'] and sha(raw['command'][1])==raw['helper_sha256']
assert sha(W/'.proof-native/x64-install-return-records-firstchecks/prelaunch-stop01.json')==p['prelaunch_stop_sha256']=='5661d5b474e1b4db89e3d57602125d687eda481ecf0d8b79022a5cec74dc8178'
out=Path('/tmp/x64-install-return-records-final-root-review.json');assert not out.exists()
out.write_text(json.dumps(dict(status='Root reviewed final eight sources, exact proof-only changes and all twelve local outcomes; kernel acceptance pending',manifest_sha256=sha(P),final_diff_sha256=sha(p['final_source_diff']),changed_proof_files=changed,successful_pairs=p['successful_pairs'],attempts=12,passes=8,ordinary_failures=4,prelaunch_stops=1,terminal_helpers=6,firstcheck_profiles=[base,lower],readback_scope='Physical records and returned branch values. ABI, initialized-prefix and enclosing-call success remain explicit; graph denotation, retained branch provenance, full fold, native ISA/compiler and final recursive audit remain open.',full_port_complete=False),indent=2)+'\n')
print('X64_RETURN_RECORDS_FINAL_ROOT_PASS',sha(out))
