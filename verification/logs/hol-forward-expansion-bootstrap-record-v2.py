from pathlib import Path
import json,hashlib,datetime
R=Path('/work/port');L=R/'verification/logs';B=Path('/tmp/conleche-field-debug');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
d=json.loads(Path('/tmp/hol-forward-expansion-bootstrap-result.json').read_text());assert d['status']=='passed'
p=L/'hol-forward-expansion-bootstrap-target.log';s=p.read_text();assert '[FORWARD INSTALLED PASS]'in s and '[FORWARD EXPANSION SERVER STARTED]'in s and 'pass=True'in s
assert not any(x in s for x in ['[FORWARD INSTALLED FAIL]','GUARD STOP','Traceback'])
for k in ['previous_checkpoint','server_source']:assert sha(R/d[k])==d[k+'_sha256']
for n,rec in d['dependency_receipts'].items():
 assert sha(R/rec['checkpoint'])==rec['checkpoint_sha256']
 for ext,h in rec['objects'].items():assert sha(B/(n.lower()+ext))==h,(n,ext)
 assert sha(R/'hol-light'/(n.lower()+'.ml'))==rec['objects']['.ml'],n
for helper_path,h in d['helper_sources'].items():assert sha(R/helper_path)==h,helper_path
assert Path('/proc/'+str(d['parent_pid'])).exists()
d.update(receipt_writer='verification/logs/hol-forward-expansion-bootstrap-record-v2.py',receipt_writer_sha256=sha(Path(__file__)),recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),status='target_kernel_passed_full_audit_pending',target_log=str(p.relative_to(R)),target_log_sha256=sha(p),scope='Exact sealed candidate telescope, operational expansion scope, canonical selected and true contexts, native-safe descendant metadata, and classified typed-leaf closure. Old Forward Installed parent remains intact. Final concrete predecessor graph law, native initialization, clean original-source registration and full replay remain pending.')
out=L/'hol-forward-expansion-bootstrap-checkpoint.json';assert not out.exists();out.write_text(json.dumps(d,indent=2)+'\n');print('EXPANSION BOOTSTRAP SEALED',d['parent_pid'],len(d['baseline_units']),'units',d['seconds'],'seconds')
