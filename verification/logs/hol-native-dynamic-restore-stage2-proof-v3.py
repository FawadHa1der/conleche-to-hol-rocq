"""UNREADY stage2 proof v3 materialization; actual33 outputs are pinned, while controller2 compilation and reviews remain pending. Never signals the retained parent.
The request child must publish its identity and block until host acknowledgment.
Both target child PGID and any newly forked warm-parent PGID are monitored;
failed attempts terminate only authenticated newly created processes.
"""
from pathlib import Path
import argparse,hashlib,json,os,re,signal,stat,subprocess,time,traceback,fcntl
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  fcntl.fcntl(f.fileno(),48,1)
  for chunk in iter(lambda:f.read(1048576),b''):h.update(chunk)
 return h.hexdigest()
ap=argparse.ArgumentParser();ap.add_argument('--proposal-sha256',required=True);ap.add_argument('--run-reviewed',action='store_true');a=ap.parse_args()
P=L/'hol-native-dynamic-restore-stage2-proof-proposal-v3.json';assert sha(P)==a.proposal_sha256;d=json.loads(P.read_text());assert sha(__file__)==d['runner_sha256']
if a.run_reviewed:
 assert d['status']=='reviewed_ready_for_proof', 'Draft: controller compilation, output pins and independent review still required'
 assert d['compiled_target_receipt'] is not None and d['compiled_target_review'] is not None
 assert d['compiled_target_root_review'] is not None
 assert d['control_build_receipt'] is not None and d['control_compiled_review'] is not None
 assert d['control_compiled_root_review'] is not None
 # Every required review/receipt must name exactly one immutable pinned file.
 # Merely changing the status string or filling a placeholder does not suffice.
 for field in ['compiled_target_receipt','compiled_target_review','compiled_target_root_review',
               'control_build_receipt','control_compiled_review','control_compiled_root_review']:
  evidence=d[field]
  assert isinstance(evidence,dict) and set(evidence)=={'path','sha256'},('review schema',field)
  path=evidence['path'];digest=evidence['sha256']
  assert isinstance(path,str) and Path(path).is_absolute(),('review path',field)
  assert isinstance(digest,str) and re.fullmatch(r'[0-9a-f]{64}',digest),('review digest',field)
  assert d['pinned_files'].get(path)==digest,('review is not pinned',field,path)
  assert sha(path)==digest,('changed required review',field,path)
 assert len(d['pending_prerequisite_outputs'])==33 and len(d['pending_controls'])==2
 for control in d['pending_prerequisite_outputs']+d['pending_controls']:
  assert control['cmo_sha256'] and control['cmi_sha256'] and control['self_crc']
  assert sha(control['cmo'])==control['cmo_sha256'] and sha(control['cmi'])==control['cmi_sha256']
assert d['limits']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
for p,h in d['pinned_files'].items():assert sha(p)==h,('changed pin',p)
if d['status']!='reviewed_ready_for_proof':
 assert not a.run_reviewed
 print(json.dumps(dict(status='unready_stage2_metadata_pins_verified_no_process_access',missing='two_controller_outputs_and_independent_reviews_and_final_readiness_materialization')));raise SystemExit(0)

def write_complete(fd,payload,pipe_buf,state,check):
 assert isinstance(payload,bytes)and pipe_buf>0
 assert state['offset']==0 and state['calls']==[] and state['events']==[]
 while state['offset']<len(payload):
  check()
  chunk=payload[state['offset']:state['offset']+pipe_buf]
  # Defer only our timeout/termination handlers across the nonblocking syscall
  # plus accounting. An already completed write is recorded before a pending
  # handler can raise; all blocking waits and external checks remain unmasked.
  mask=signal.pthread_sigmask(signal.SIG_BLOCK,{signal.SIGALRM,signal.SIGTERM})
  retry=False
  try:
   try:n=os.write(fd,chunk)
   except InterruptedError:state['events'].append(dict(offset=state['offset'],event='EINTR'));retry=True
   except BlockingIOError:state['events'].append(dict(offset=state['offset'],event='EAGAIN'));retry=True
   else:
    assert 0<=n<=len(chunk),('invalid write count',n,len(chunk))
    state['calls'].append(dict(offset=state['offset'],requested=len(chunk),count=n))
    state['offset']+=n
    retry=n==0
  finally:signal.pthread_sigmask(signal.SIG_SETMASK,mask)
  if retry:time.sleep(.05)
 assert state['offset']==len(payload)

def host():
 v=subprocess.check_output(['/usr/bin/vm_stat'],text=True,timeout=10);page=int(re.search(r'page size of (\d+) bytes',v).group(1));count=int(re.search(r'^Pages free:\s+(\d+)\.',v,re.M).group(1))
 q=subprocess.check_output(['/usr/bin/memory_pressure','-Q'],text=True,timeout=10)
 return dict(actual_free_kib=count*page//1024,pressure_free_percent=int(re.search(r'free percentage: (\d+)%',q).group(1)))

def rows():
 raw=subprocess.check_output(['/bin/ps','-axo','pid=,ppid=,pgid=,rss=,state=,comm='],text=True,timeout=10)
 return [dict(pid=int(s[0]),ppid=int(s[1]),pgid=int(s[2]),rss_kib=int(s[3]),state=s[4],command=s[5])for line in raw.splitlines()if len(s:=line.split(None,5))==6]

def identity(pid):
 r=[x for x in rows()if x['pid']==pid];assert len(r)==1
 born=subprocess.check_output(['/bin/ps','-p',str(pid),'-o','lstart='],text=True,timeout=10).strip()
 cmd=subprocess.check_output(['/bin/ps','-p',str(pid),'-o','command='],text=True,timeout=10).strip()
 assert born and cmd
 return dict(pid=pid,pgid=r[0]['pgid'],start_lstart=born,command=cmd)

def complete_lines(path,count):
 if not path.exists():return None
 text=path.read_text()
 if not text.endswith('\n'):return None
 lines=text.splitlines()
 if len(lines)<count:return None
 assert len(lines)==count,('malformed control file',str(path))
 return lines

def present(ident):
 r=[x for x in rows()if x['pid']==ident['pid']]
 if not r:
  # A second fresh absence check rejects a PID that reappears/reuses the slot.
  assert not any(x['pid']==ident['pid']for x in rows()),('PID reappeared',ident)
  return False
 try:current=identity(ident['pid'])
 except (AssertionError,subprocess.CalledProcessError):
  # A normally exiting child may disappear between the first process list and
  # the identity samples. Only two fresh absence checks permit this outcome.
  # Any still-present PID, monitor failure, or observed identity mismatch fails.
  if any(x['pid']==ident['pid']for x in rows()):raise
  assert not any(x['pid']==ident['pid']for x in rows()),('PID reappeared',ident)
  return False
 assert current==ident,('PID identity changed',ident,current)
 return True


def collect_state_ledger(tail):
 # Pure parsing only. These are all thirteen protocol labels actually emitted
 # by the pinned prestate/export auditors; no catchall label is accepted.
 protocol_patterns={
  'BEFORE AXIOM':r'(\d+) ([0-9a-f]+)',
  'PRESTATE PASS':r'source_axioms=3 definitions=(\d+) rewrites=(\d+) types=(\d+) constants=(\d+)',
  'EXPECTED':r'(\S+) ([0-9a-f]+)',
  'EXPORT':r'(\S+) ([0-9a-f]+)',
  'DECLARATION EXPECTED':r'(\S+) ([0-9a-f]+)',
  'DECLARATION ACTUAL':r'(\S+) ([0-9a-f]+)',
  'REGISTRATION WITNESS':r'(\S+) ([0-9a-f]+)',
  'AFTER AXIOM':r'(\d+) ([0-9a-f]+)',
  'NEW DEFINITION':r'(\d+) ([0-9a-f]+)',
  'NEW TYPE':r'(\d+) ([0-9a-f]+) (\d+)',
  'NEW CONSTANT':r'(\d+) ([0-9a-f]+)',
  'STATE DELTA':r'definitions_before=(\d+) definitions_after=(\d+) new_definitions=(\d+) new_constants=(\d+) new_types=(\d+) declaration_pairs=37 registration_witnesses=46 independent_delta_review_pending=true',
  'EXPORT AUDIT PASS':r'closed_exports=146 exactly_three_source_axioms=true state_delta_recorded=true'
 }
 protocol_start='[DYNAMIC RESTORE STAGE2'
 classified={label:[] for label in protocol_patterns};protocol_row_count=0;consumed=set()
 for line in tail.split('\n'):
  if protocol_start not in line:continue
  assert line.startswith(protocol_start+' '),('misplaced or malformed protocol prefix',line)
  matches=[]
  for label,pattern in protocol_patterns.items():
   prefix=protocol_start+' '+label+'] '
   match=re.fullmatch(re.escape(prefix)+pattern,line,flags=re.ASCII)
   if match is not None:matches.append((label,match.groups()))
  assert len(matches)==1,('unknown or malformed stage2 protocol row',line)
  label,groups=matches[0];classified[label].append(groups);protocol_row_count+=1
 def rows_for(label,pattern):
  assert label in protocol_patterns and pattern==protocol_patterns[label],('unlisted protocol parser',label)
  assert label not in consumed,('protocol label consumed twice',label)
  consumed.add(label)
  return classified[label]
 def encoded(value):
  assert value and len(value)%2==0
  b=bytes.fromhex(value);assert b.hex()==value and b.decode()
  return dict(hex=value,sha256=hashlib.sha256(b).hexdigest())
 def indexed_terms(label,count=None):
  rows=rows_for(label,r'(\d+) ([0-9a-f]+)')
  assert [i for i,_ in rows]==[str(i)for i in range(len(rows))]
  if count is not None:assert len(rows)==count
  return [dict(index=int(i),**encoded(value))for i,value in rows]
 def named_terms(label,names):
  rows=rows_for(label,r'(\S+) ([0-9a-f]+)')
  assert [name for name,_ in rows]==names and len(set(names))==len(names)
  return [dict(name=name,**encoded(value))for name,value in rows]
 before=indexed_terms('BEFORE AXIOM',3);after=indexed_terms('AFTER AXIOM',3)
 assert before==after,'ordered source axioms changed'
 expected_exports=named_terms('EXPECTED',d['expected_exports'])
 actual_exports=named_terms('EXPORT',d['expected_exports'])
 audit_pass=rows_for('EXPORT AUDIT PASS',r'closed_exports=146 exactly_three_source_axioms=true state_delta_recorded=true')
 assert len(audit_pass)==1 and len(expected_exports)==len(actual_exports)==146
 declarations_expected=named_terms('DECLARATION EXPECTED',d['expected_declaration_names'])
 declarations_actual=named_terms('DECLARATION ACTUAL',d['expected_declaration_names'])
 witnesses=named_terms('REGISTRATION WITNESS',d['expected_registration_witnesses'])
 definitions=indexed_terms('NEW DEFINITION')
 constants=indexed_terms('NEW CONSTANT')
 tyrows=rows_for('NEW TYPE',r'(\d+) ([0-9a-f]+) (\d+)')
 assert [i for i,_,_ in tyrows]==['0','1','2']
 types=[]
 for i,name,arity in tyrows:
  assert str(int(arity))==arity
  value=bytes.fromhex(name);assert value.hex()==name
  types.append(dict(index=int(i),name=value.decode(),arity=int(arity),name_hex=name))
 assert sorted((t['name'],t['arity'])for t in types)==sorted((t['name'],t['arity'])for t in d['expected_new_types'])
 delta=rows_for('STATE DELTA',r'definitions_before=(\d+) definitions_after=(\d+) new_definitions=(\d+) new_constants=(\d+) new_types=(\d+) declaration_pairs=37 registration_witnesses=46 independent_delta_review_pending=true')
 assert len(delta)==1
 n0,n1,nd,nc,nt=map(int,delta[0]);assert (n0,n1-nd)==(d['expected_prestate']['definitions'],d['expected_prestate']['definitions'])
 assert nd==len(definitions)>=18 and nc==len(constants)and nt==len(types)==3
 pre=rows_for('PRESTATE PASS',r'source_axioms=3 definitions=(\d+) rewrites=(\d+) types=(\d+) constants=(\d+)')
 assert len(pre)==1 and int(pre[0][0])==n0 and int(pre[0][1])==d['expected_prestate']['rewrites']
 ordered=[]
 for i in range(3):ordered.append('[DYNAMIC RESTORE STAGE2 BEFORE AXIOM] '+str(i)+' ')
 ordered.append('[DYNAMIC RESTORE STAGE2 PRESTATE PASS]')
 for name in d['expected_exports']:ordered += ['[DYNAMIC RESTORE STAGE2 EXPECTED] '+name+' ','[DYNAMIC RESTORE STAGE2 EXPORT] '+name+' ']
 for name in d['expected_declaration_names']:ordered += ['[DYNAMIC RESTORE STAGE2 DECLARATION EXPECTED] '+name+' ','[DYNAMIC RESTORE STAGE2 DECLARATION ACTUAL] '+name+' ']
 for name in d['expected_registration_witnesses']:ordered.append('[DYNAMIC RESTORE STAGE2 REGISTRATION WITNESS] '+name+' ')
 for label,items in [('AFTER AXIOM',after),('NEW DEFINITION',definitions),('NEW TYPE',types),('NEW CONSTANT',constants)]:
  for item in items:ordered.append('[DYNAMIC RESTORE STAGE2 '+label+'] '+str(item['index'])+' ')
 ordered += ['[DYNAMIC RESTORE STAGE2 STATE DELTA]','[DYNAMIC RESTORE STAGE2 EXPORT AUDIT PASS]']
 positions=[tail.index(marker)for marker in ordered]
 assert all(a<b for a,b in zip(positions,positions[1:]))
 assert consumed==set(protocol_patterns),'unconsumed protocol label'
 assert protocol_row_count==sum(len(classified[label])for label in consumed)
 return dict(encoding='native_export_term-v1',before_axioms=before,after_axioms=after,
   declaration_expected=declarations_expected,declaration_actual=declarations_actual,
   registration_witnesses=witnesses,new_definition_conclusions=definitions,
   new_constant_atom_and_type_encodings=constants,new_types=types,
   definition_count_before=n0,definition_count_after=n1,new_definition_count=nd,
   new_constant_count=nc,new_type_count=nt,
    state_marker_order_verified=True,protocol_labels=list(protocol_patterns),protocol_row_count=protocol_row_count,
    all_protocol_rows_classified_and_consumed_once=True,independent_structural_and_registration_audit_pending=True,
   hypothesis_evidence='Pinned audit controls check actual hypotheses; no separate hypothesis-term serialization.',
   definition_witness_free_variables='Direct definitions universally close original free variables; recursion quotations preserve exact original scope. No blanket closure claim for auxiliary witnesses.')

old=d['old_parent_identity'];opid=old['pid'];OD=Path(d['old_session_directory']);ND=Path(d['new_session_directory']);Q=Path(d['request_directory'])
assert identity(opid)==old
def authenticate_retained_parents(allow_selected_append=False):
 authpath=Path(d['parent_authentication']['path'])
 assert sha(authpath)==d['parent_authentication']['sha256']
 auth=json.loads(authpath.read_text());rr=rows();observations=[]
 assert len(auth['native_parents'])==18 and auth['selected_parent']==old
 for entry in auth['native_parents']:
  expected=entry['identity'];pid=expected['pid'];directory=Path(entry['session_directory'])
  actual=identity(pid);assert actual==expected
  members=[r for r in rr if r['pgid']==expected['pgid']]
  assert len(members)==1 and members[0]['pid']==pid and members[0]['state'].startswith('S')
  assert not any(r['ppid']==pid for r in rr) and not(directory/'active.pid').exists()
  assert stat.S_ISFIFO((directory/'queue').lstat().st_mode)
  assert (directory/'server.pid').read_text()==str(pid)+'\n'
  assert sha(directory/'baseline-units.txt')==entry['baseline_sha256']
  assert len((directory/'baseline-units.txt').read_text().splitlines())==entry['baseline_units']
  for path,digest in entry['current_metadata_pins'].items():
   if allow_selected_append and pid==opid and Path(path)==directory/'session.log':
    with Path(path).open('rb')as stream:
     fcntl.fcntl(stream.fileno(),48,1)
     prefix=stream.read(entry['current_session_log_bytes'])
    assert hashlib.sha256(prefix).hexdigest()==digest
   else:assert sha(path)==digest,('retained metadata changed',path)
  observations.append(actual)
 return observations
retained_before=authenticate_retained_parents()
initial=host();assert initial['actual_free_kib']>=6291456 and initial['pressure_free_percent']>=20,initial
assert any(x['pgid']==os.getpgrp()for x in rows()),'monitor invisible'
if not a.run_reviewed:
 print(json.dumps(dict(status='native_warm_inputs_parent_monitors_verified_no_request',host=initial)));raise SystemExit(0)
assert not Q.exists()and not ND.exists();Q.mkdir(parents=True);ND.mkdir();os.mkfifo(Q/'ack',0o600)
oldlog=OD/'session.log';offset=oldlog.stat().st_size
request='\t'.join(d['load_objects'])+'\n';assert hashlib.sha256(request.encode()).hexdigest()==d['request_sha256']
(Q/'request.txt').write_text(request)
report=dict(status='not_passed',proposal_sha256=a.proposal_sha256,old_parent_identity=old,old_log_offset=offset,request_sha256=d['request_sha256'],
 limits=d['limits'],old_parent_never_signalled=True,linux_parents_untouched=True,linux_liveness_or_restoration_claim=False,retained_native18_before=retained_before,initial_host_sample=initial)
write_state=dict(offset=0,calls=[],events=[]);pipe_buf=os.pathconf(OD/'queue','PC_PIPE_BUF');assert pipe_buf>0
child=None;newparent=None;observed={};cleanup=[];discovery_errors=[];samples=[];stop=None;error=None;keep=False;acked=False;sent=False;peak=0;minfree=initial['actual_free_kib'];minpct=initial['pressure_free_percent'];start=time.monotonic()

def interrupted(signum,frame):raise RuntimeError('warm interrupted '+str(signum))
def expired(signum,frame):raise TimeoutError('native warm180second deadline')
signal.signal(signal.SIGTERM,interrupted);signal.signal(signal.SIGALRM,expired);signal.setitimer(signal.ITIMER_REAL,180)

def record_new(pid,expected_ppid=None):
 assert pid!=opid and pid!=os.getpid()
 ident=identity(pid);r=[x for x in rows()if x['pid']==pid][0]
 assert ident['command']==old['command']
 if expected_ppid is not None:assert r['ppid']==expected_ppid,(pid,r,expected_ppid)
 assert ident['pgid']==pid,(pid,ident)
 observed[pid]=ident;return ident

def discover_for_cleanup():
 global child,newparent
 # Recover exact identities if an exception/floor-stop occurred before normal
 # admission discovery. The source nonce binds this one request, not an old PID.
 marker=complete_lines(Q/'child-identity.txt',4);active=complete_lines(OD/'active.pid',1)
 if child is None and marker is not None and active is not None:
  if len(marker)==4:
   pid=int(marker[0])
   assert marker==[str(pid),str(opid),'expected_pgid='+str(pid),d['nonce']]
   assert (OD/'active.pid').read_text()==str(pid)+'\n'
   child=record_new(pid,opid);report['child_identity']=child
 if child is not None and newparent is None:
  tail=oldlog.read_bytes()[offset:].decode()
  started=re.findall(r'^\[NATIVE DYNAMIC RESTORE STAGE2 SERVER STARTED\] (\d+)\n',tail,re.M)
  assert len(started)<=1
  pid=None
  newpidlines=complete_lines(ND/'server.pid',1)
  if newpidlines is not None:pid=int(newpidlines[0])
  elif started:pid=int(started[0])
  if pid is not None and any(r['pid']==pid for r in rows()):
   if started:assert int(started[0])==pid
   newparent=record_new(pid);report['new_parent_identity']=newparent

def frame_check():
 global minfree,minpct,stop
 assert time.monotonic()-start<180,'request framing deadline'
 assert identity(opid)==old and not(OD/'active.pid').exists()
 h=host();minfree=min(minfree,h['actual_free_kib']);minpct=min(minpct,h['pressure_free_percent'])
 sample=dict(seconds=round(time.monotonic()-start,3),phase='framing',request_bytes_written=write_state['offset'],new_groups_rss_kib=0,host=h,processes=[]);samples.append(sample)
 if h['actual_free_kib']<2097152 or h['pressure_free_percent']<20:
  stop=sample;raise RuntimeError('native warm resource guard while framing')

try:
 fd=os.open(OD/'queue',os.O_WRONLY|os.O_NONBLOCK)
 try:write_complete(fd,request.encode(),pipe_buf,write_state,frame_check)
 finally:os.close(fd)
 sent=True
 while True:
  assert identity(opid)==old
  rr=rows();tail=oldlog.read_bytes()[offset:].decode()
  marker=complete_lines(Q/'child-identity.txt',4);active=complete_lines(OD/'active.pid',1)
  if child is None and marker is not None and active is not None:
   assert len(marker)==4
   pid=int(marker[0]);assert marker==[str(pid),str(opid),'expected_pgid='+str(pid),d['nonce']]
   assert (OD/'active.pid').read_text()==str(pid)+'\n'
   child=record_new(pid,opid);report['child_identity']=child
  # The admission module blocks until the exact PID/start/PGID has been checked.
  if child is not None and not acked:
   assert present(child) and (OD/'active.pid').read_text()==str(child['pid'])+'\n'
   try:fd=os.open(Q/'ack',os.O_WRONLY|os.O_NONBLOCK)
   except OSError as e:
    if e.errno!=6:raise
   else:
    try:
     ack=d['nonce']+':'+str(child['pid'])+'\n';assert os.write(fd,ack.encode())==len(ack)
    finally:os.close(fd)
    acked=True;report['acknowledged_identity']=child
  # Discover the warm child even in the interval before it writes server.pid.
  if child is not None:
   for r in rr:
    if r['ppid']==child['pid'] and r['pid']not in observed:
     if r['pgid']==r['pid']:
      candidate=record_new(r['pid'],child['pid'])
      assert newparent is None or newparent==candidate
      newparent=candidate;report['new_parent_identity']=candidate
   newpidlines=complete_lines(ND/'server.pid',1)
   if newpidlines is not None:
    pid=int(newpidlines[0])
    if newparent is None:newparent=record_new(pid)
    assert newparent['pid']==pid
    if (ND/'origin.txt').exists():
     assert (ND/'origin.txt').read_text().splitlines()==[str(child['pid']),str(pid),str(pid),d['nonce']]
  tracked=[r for r in rr if (child and r['pgid']==child['pgid'])or(newparent and r['pgid']==newparent['pgid'])]
  # Also count the brief fork-before-setsid interval once, by PID.
  if child:
   tracked={r['pid']:r for r in tracked}
   for r in rr:
    if r['ppid']==child['pid']:tracked[r['pid']]=r
   tracked=list(tracked.values())
  h=host();rss=sum(r['rss_kib']for r in tracked);peak=max(peak,rss);minfree=min(minfree,h['actual_free_kib']);minpct=min(minpct,h['pressure_free_percent'])
  sample=dict(seconds=round(time.monotonic()-start,3),new_groups_rss_kib=rss,host=h,processes=tracked);samples.append(sample)
  if rss>1048576 or h['actual_free_kib']<2097152 or h['pressure_free_percent']<20:
   stop=sample;raise RuntimeError('native warm resource guard')
  for bad in d['forbidden_markers']:assert bad not in tail,('failure marker',bad)
  if child is not None and not present(child) and not(OD/'active.pid').exists():
   assert acked
   # File removal and exit/READY publication are distinct source operations.
   # Absence alone never accepts a replay: wait for the complete old-parent
   # success boundary and new-parent READY under the same running deadline.
   completed=(tail.count('[NATIVE DYNAMIC RESTORE STAGE1 CHILD EXIT] 0')==1 and
              tail.count('[NATIVE DYNAMIC RESTORE STAGE1 PASS]')==1 and
              tail.count('[NATIVE DYNAMIC RESTORE STAGE1 READY]')==1)
   if completed and newparent is not None and (ND/'session.log').exists()and '[NATIVE DYNAMIC RESTORE STAGE2 READY]'in (ND/'session.log').read_text():break
  time.sleep(.1)
 assert child is not None and newparent is not None and acked
 tail=oldlog.read_bytes()[offset:].decode();newtext=(ND/'session.log').read_text()
 assert tail.count('[NATIVE DYNAMIC RESTORE STAGE1 READY]')==1 and tail.count('[NATIVE DYNAMIC RESTORE STAGE2 SERVER STARTED] '+str(newparent['pid']))==1
 assert tail.count('[NATIVE DYNAMIC RESTORE STAGE2 ADMITTED] '+str(child['pid'])+' '+d['nonce'])==1
 for marker in d['required_old_log_markers']:assert tail.count(marker)==1,(marker,tail.count(marker))
 assert tail.index('[NATIVE DYNAMIC RESTORE STAGE2 ADMITTED]')<tail.index('[DYNAMIC RESTORE STAGE2 PRESTATE PASS]')<tail.index('[DYNAMIC RESTORE STAGE2 EXPORT AUDIT PASS]')<tail.index('[NATIVE DYNAMIC RESTORE STAGE2 SERVER STARTED]')<tail.index('[NATIVE DYNAMIC RESTORE STAGE1 PASS]')<tail.index('[NATIVE DYNAMIC RESTORE STAGE1 CHILD EXIT] 0')<tail.index('[NATIVE DYNAMIC RESTORE STAGE1 READY]')
 expected_terms=re.findall(r'^\[DYNAMIC RESTORE STAGE2 EXPECTED\] (\S+) ([0-9a-f]+)$',tail,re.M)
 exports=re.findall(r'^\[DYNAMIC RESTORE STAGE2 EXPORT\] (\S+) ([0-9a-f]+)$',tail,re.M)
 assert [n for n,_ in exports]==[n for n,_ in expected_terms]==d['expected_exports']
 assert tail.count('[DYNAMIC RESTORE STAGE2 EXPECTED] ')==len(expected_terms) and tail.count('[DYNAMIC RESTORE STAGE2 EXPORT] ')==len(exports)
 state_ledger=collect_state_ledger(tail)
 ledger=[]
 for (name,value),(expected_name,expected_value) in zip(exports,expected_terms):
  assert expected_name==name
  b=bytes.fromhex(value);eb=bytes.fromhex(expected_value);assert b and b.decode() and eb and eb.decode()
  ledger.append(dict(name=name,hypotheses=[],expected_hex=expected_value,expected_sha256=hashlib.sha256(eb).hexdigest(),conclusion_hex=value,conclusion_sha256=hashlib.sha256(b).hexdigest(),encoding='native_export_term-v1',independent_term_audit_pending=True))
 ordered=['[DYNAMIC RESTORE STAGE2 PRESTATE PASS]']
 for name in d['expected_exports']:ordered += ['[DYNAMIC RESTORE STAGE2 EXPECTED] '+name+' ','[DYNAMIC RESTORE STAGE2 EXPORT] '+name+' ']
 ordered += ['[DYNAMIC RESTORE STAGE2 EXPORT AUDIT PASS]']
 positions=[tail.index(marker) for marker in ordered];assert positions==sorted(positions)
 assert newtext.count('[NATIVE DYNAMIC RESTORE STAGE2 BASELINE] units='+str(len(d['expected_baseline_units']))+' nonce='+d['nonce'])==1
 assert newtext.count('[NATIVE DYNAMIC RESTORE STAGE2 READY]')==1
 assert (ND/'baseline-units.txt').read_text().splitlines()==d['expected_baseline_units']
 assert stat.S_ISFIFO((ND/'queue').stat().st_mode)and not(ND/'active.pid').exists()
 assert (ND/'origin.txt').read_text().splitlines()==[str(child['pid']),str(newparent['pid']),str(newparent['pgid']),d['nonce']]
 for p,h in d['pinned_files'].items():assert sha(p)==h,('input changed',p)
 assert identity(opid)==old and identity(newparent['pid'])==newparent and not present(child)
 rr=rows()
 for ident in [old,newparent]:
  group=[r for r in rr if r['pgid']==ident['pgid']];assert len(group)==1 and group[0]['pid']==ident['pid']and group[0]['state'].startswith('S'),group
  assert not any(r['ppid']==ident['pid']for r in rr)
 assert not(OD/'active.pid').exists()
 retained_after=authenticate_retained_parents(allow_selected_append=True)
 assert retained_after==retained_before
 (Q/'target.log').write_text(tail);(Q/'export-ledger.json').write_text(json.dumps(ledger,indent=2)+'\n')
 (Q/'state-ledger.json').write_text(json.dumps(state_ledger,indent=2)+'\n')
 report.update(status='native_dynamic_restore_stage2_proof_ready_pending_independent_review',new_parent_retained=True,child_actual_exit_verified=True,
   request_write_state=write_state,request_bytes=len(request.encode()),pipe_buf=pipe_buf,request_frame_complete=True,
   new_parent_identity=newparent,old_parent_identity=old,new_baseline_units=d['expected_baseline_units'],
   baseline_sha256=sha(ND/'baseline-units.txt'),new_session_log=str(ND/'session.log'),new_session_log_bytes=(ND/'session.log').stat().st_size,
   new_session_log_sha256=sha(ND/'session.log'),target_log=str(Q/'target.log'),target_log_sha256=sha(Q/'target.log'),
   export_ledger=str(Q/'export-ledger.json'),export_ledger_sha256=sha(Q/'export-ledger.json'),closed_exports=146,expected_actual_term_pairs=146,independent_term_audit_pending=True,
   state_ledger=str(Q/'state-ledger.json'),state_ledger_sha256=sha(Q/'state-ledger.json'),independent_registration_audit_pending=True,
   declaration_pairs=37,registration_witnesses=46,new_definition_count=state_ledger['new_definition_count'],new_constant_count=state_ledger['new_constant_count'],new_type_count=3,
   retained_native18_after=retained_after,source_axioms=3,new_groups=observed,elapsed_seconds=round(time.monotonic()-start,3),samples=samples,
   peak_new_groups_rss_kib=peak,minimum_actual_free_kib=minfree,minimum_pressure_free_percent=minpct,
   cleanup=[],guard_stop=None,exception=None)
 (Q/'checkpoint.json').write_text(json.dumps(report,indent=2)+'\n');keep=True
except BaseException:error=traceback.format_exc()
finally:
 signal.setitimer(signal.ITIMER_REAL,0)
 # A pending handler can raise immediately after the terminal write. The
 # signal-masked accounting determines cleanup even before sent=True executes.
 sent=write_state['offset']==len(request.encode())
 if not keep:
  # Admission blocks before proof work. Give its exact marker/active-PID pair a
  # bounded chance to appear even if monitoring failed immediately after enqueue.
  until=time.monotonic()+5
  while sent and child is None and time.monotonic()<until:
   try:discover_for_cleanup()
   except BaseException:discovery_errors.append(traceback.format_exc())
   if child is not None:break
   time.sleep(.1)
  try:discover_for_cleanup()
  except BaseException:discovery_errors.append(traceback.format_exc())
  # Signal only exact authenticated request/warm groups. The old parent is never
  # included. Recheck birth+command immediately before any signal (PID reuse).
  for pid,ident in reversed(list(observed.items())):
   try:
    if present(ident):
     assert pid==ident['pgid']and pid!=opid
     cleanup.append(dict(identity=ident,signal='SIGTERM'));os.killpg(pid,signal.SIGTERM)
     end=time.monotonic()+5
     while present(ident)and time.monotonic()<end:time.sleep(.1)
     if present(ident):
      cleanup.append(dict(identity=ident,signal='SIGKILL'));os.killpg(pid,signal.SIGKILL)
      end=time.monotonic()+5
      while present(ident)and time.monotonic()<end:time.sleep(.1)
   except ProcessLookupError:pass
   except BaseException:error=(error or'')+'\nCLEANUP FAILURE\n'+traceback.format_exc()
  # The warm fork can finish publishing its PID just after the target group
  # exits. Its exact STARTED marker/origin identifies it independently of PPID.
  until=time.monotonic()+2
  while sent and time.monotonic()<until:
   try:
    discover_for_cleanup()
    if newparent is not None and present(newparent):
     pid=newparent['pid'];assert pid!=opid and pid==newparent['pgid']
     cleanup.append(dict(identity=newparent,signal='SIGTERM',late_warm_discovery=True))
     os.killpg(pid,signal.SIGTERM)
     end=time.monotonic()+5
     while present(newparent)and time.monotonic()<end:time.sleep(.1)
     if present(newparent):
      cleanup.append(dict(identity=newparent,signal='SIGKILL',late_warm_discovery=True));os.killpg(pid,signal.SIGKILL)
      end=time.monotonic()+5
      while present(newparent)and time.monotonic()<end:time.sleep(.1)
   except ProcessLookupError:pass
   except BaseException:discovery_errors.append(traceback.format_exc())
   time.sleep(.1)
  end=time.monotonic()+5
  while (OD/'active.pid').exists()and time.monotonic()<end:time.sleep(.1)
  report.update(status='native_dynamic_restore_stage2_proof_failed_or_guarded',new_parent_retained=False,request_sent=sent,
    request_write_state=write_state,request_bytes=len(request.encode()),pipe_buf=pipe_buf,
    queue_cleanliness='unaccepted_partial_request'if 0<write_state['offset']<len(request.encode())else'failure_boundary_requires_review',
    child_acknowledged=acked,new_groups=observed,guard_stop=stop,exception=error,cleanup=cleanup,discovery_errors=discovery_errors,samples=samples,
    elapsed_seconds=round(time.monotonic()-start,3),peak_new_groups_rss_kib=peak,
    minimum_actual_free_kib=minfree,minimum_pressure_free_percent=minpct,
    remaining_authenticated_new_processes=[v for v in observed.values()if present(v)],
    old_active_file_exists=(OD/'active.pid').exists())
  (Q/'target.log').write_bytes(oldlog.read_bytes()[offset:]);report['target_log']=str(Q/'target.log');report['target_log_sha256']=sha(Q/'target.log')
  (Q/'checkpoint.json').write_text(json.dumps(report,indent=2)+'\n')
p=Q/'checkpoint.json';print(json.dumps(dict(status=report['status'],checkpoint=str(p),sha256=sha(p),child=child,
 new_parent=newparent,new_parent_retained=keep,elapsed_seconds=report['elapsed_seconds'],peak_new_groups_rss_kib=peak,
 minimum_actual_free_kib=minfree,minimum_pressure_free_percent=minpct)),flush=True)
raise SystemExit(0 if keep else 1)
