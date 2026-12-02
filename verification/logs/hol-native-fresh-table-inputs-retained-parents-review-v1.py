"""Read-only authentication of the thirteen native and 48 original Linux parents.
No signals, FIFO writes, kernel commands, compilation or proof loads occur.
"""
from pathlib import Path
import hashlib,json,subprocess,argparse,stat,datetime
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
P=L/'hol-native-fresh-table-inputs-retained-parent-identities-v1.json'
assert sha(P)=='7f2d6e7e3f51f3e4449dd831ec27effe46d2fde98e26285087b54a37e13747e4'
j=json.loads(P.read_text());I=R/j['linux_original_inventory'];assert sha(I)==j['linux_original_inventory_sha256']
raw=subprocess.check_output(['/bin/ps','-axo','pid=,ppid=,pgid=,rss=,state=,comm='],text=True,timeout=10)
rows=[dict(pid=int(s[0]),ppid=int(s[1]),pgid=int(s[2]),rss_kib=int(s[3]),state=s[4],command=s[5])for line in raw.splitlines()if len(s:=line.split(None,5))==6]
native=[]
for e in j['native_parents']:
 d=e['identity'];pid=d['pid'];D=Path(e['session_directory'])
 group=[x for x in rows if x['pgid']==d['pgid']]
 assert len(group)==1 and group[0]['pid']==pid and group[0]['state'].startswith('S'),group
 assert not any(x['ppid']==pid for x in rows)
 actual=dict(pid=pid,pgid=d['pgid'],start_lstart=subprocess.check_output(['/bin/ps','-p',str(pid),'-o','lstart='],text=True,timeout=10).strip(),command=subprocess.check_output(['/bin/ps','-p',str(pid),'-o','command='],text=True,timeout=10).strip())
 assert actual==d
 assert (D/'server.pid').read_text()==str(pid)+'\n' and not(D/'active.pid').exists()
 assert stat.S_ISFIFO((D/'queue').stat().st_mode)
 assert sha(D/'baseline-units.txt')==e['baseline_sha256'] and len((D/'baseline-units.txt').read_text().splitlines())==e['baseline_units']
 native.append(dict(identity=actual,baseline_units=e['baseline_units'],idle_group=True,no_children=True,no_active_file=True))
# The stdin program below performs filesystem reads only inside the existing
# container. The expected original inventory is embedded to avoid mutating it.
linux_code=r'''
from pathlib import Path
import json,hashlib,datetime
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
I=Path('/work/port/verification/logs/hol-retained-parent-memory-inventory-v3.json')
assert sha(I)=='3197ba5f726b1e673bfa2525063198ae93d18767abaf72307ba1ddd23310849f'
j=json.loads(I.read_text());assert len(j['parents'])==48
assert sha('/tmp/conleche-field-debug/kernel')==j['kernel_sha256']
def status(p):return dict(line.split(':',1)for line in(p/'status').read_text().splitlines()if ':'in line)
expected={e['pid']for e in j['parents']};found=set()
for p in Path('/proc').iterdir():
 if not p.name.isdigit():continue
 try:
  if(p/'cmdline').read_bytes()==b'ocamlrun\0/tmp/conleche-field-debug/kernel\0':found.add(int(p.name))
 except(FileNotFoundError,ProcessLookupError,PermissionError):pass
assert found==expected,(sorted(found-expected),sorted(expected-found))
result=[]
for e in j['parents']:
 pid=e['pid'];p=Path('/proc')/str(pid);cmd=(p/'cmdline').read_bytes()
 assert cmd==b'ocamlrun\0/tmp/conleche-field-debug/kernel\0'
 start=int((p/'stat').read_text().rsplit(')',1)[1].split()[19]);assert start==e['start_ticks']
 state=status(p)['State'].strip();assert state.startswith('S'),(pid,state)
 children=sorted({int(x)for t in(p/'task').iterdir()for x in(t/'children').read_text().split()});assert not children
 pid_files=[]
 for f in e['pid_files']:
  fp=Path(f['path']);assert int(fp.read_text().strip())==pid
  active=fp.with_name(f['slug']+'-active.pid');assert not active.exists()
  log=fp.with_name(f['slug']+'-debug.log');tail=log.read_text().splitlines()[-1]
  assert tail==f['log_tail'],(pid,tail,f['log_tail'])
  pid_files.append(dict(path=str(fp),active_absent=True,log_tail=tail))
 assert pid_files
 receipt=e['preferred_accepted_receipt'];rp=Path('/work/port')/receipt['path'];assert sha(rp)==receipt['sha256']
 assert int((p/'stat').read_text().rsplit(')',1)[1].split()[19])==start
 assert not sorted({int(x)for t in(p/'task').iterdir()for x in(t/'children').read_text().split()})
 result.append(dict(pid=pid,start_ticks=start,command=cmd.replace(b'\0',b' ').decode(),state=state,children=[],pid_files=pid_files,accepted_receipt=receipt['path'],accepted_receipt_sha256=receipt['sha256'],receipt_exact_start_match=receipt['exact_start_match']))
print(json.dumps(dict(status='all_48_exact_original_linux_parents_authenticated_idle',original_inventory_sha256=sha(I),kernel_sha256=j['kernel_sha256'],parents=result,identity_limit='Current PID/start/cmdline compared to the frozen v3 observed identities; earlier receipts lacking start ticks remain explicitly marked. No new historical-byte identity is inferred.',no_parent_action=True),sort_keys=True))
'''
cp=subprocess.run(['/usr/local/bin/docker','exec','-i',j['container'],'python3','-'],input=linux_code,check=True,capture_output=True,text=True,timeout=60)
linux=json.loads(cp.stdout);assert len(linux['parents'])==48
result=dict(status='fresh_table_inputs_all_61_retained_parents_read_only_verified',identity_manifest_sha256=sha(P),reviewer_sha256=sha(__file__),native_parents=native,native_count=len(native),linux=linux,linux_count=48,all_retained=61,no_compiler_proof_fifo_signal_or_parent_action=True)
ap=argparse.ArgumentParser();ap.add_argument('--output');a=ap.parse_args()
s=json.dumps(result,indent=2)+'\n'
if a.output:
 out=Path(a.output);assert not out.exists();out.write_text(s)
print(s,end='')
