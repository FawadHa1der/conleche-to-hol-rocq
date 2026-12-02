from pathlib import Path
import json,hashlib,re,datetime,time
R=Path('/work/port');L=R/'verification/logs';B=Path('/tmp/conleche-field-debug')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def status_fields(text):
 out={}
 for line in text.splitlines():
  if ':' in line:
   k,v=line.split(':',1);out[k]=v.strip()
 return out
live={}
for p in Path('/proc').iterdir():
 if not p.name.isdigit():continue
 try:
  cmd=(p/'cmdline').read_bytes()
  if cmd!=b'ocamlrun\x00/tmp/conleche-field-debug/kernel\x00':continue
  st=status_fields((p/'status').read_text());start=int((p/'stat').read_text().rsplit(')',1)[1].split()[19])
  sm=status_fields((p/'smaps_rollup').read_text())
  live[int(p.name)]={'pid':int(p.name),'start_ticks':start,'os_parent_pid':int(st['PPid']),'state':st['State'],'command':cmd.replace(b'\0',b' ').decode(),'rss_kib':int(st.get('VmRSS','0 kB').split()[0]),'pss_kib':int(sm.get('Pss','0 kB').split()[0]),'private_resident_kib':sum(int(sm.get(k,'0 kB').split()[0])for k in ['Private_Clean','Private_Dirty','Private_Hugetlb']),'swap_kib':int(sm.get('Swap','0 kB').split()[0]),'swap_pss_kib':int(sm.get('SwapPss','0 kB').split()[0]),'children':sorted({int(x)for t in(p/'task').iterdir()for x in(t/'children').read_text().split()}),'pid_files':[],'matching_accepted_warm_receipts':[]}
 except(FileNotFoundError,ProcessLookupError,PermissionError):continue
for p in B.glob('*server.pid'):
 try:pid=int(p.read_text().strip())
 except(ValueError,FileNotFoundError):continue
 if pid in live:
  slug=p.name[:-len('-server.pid')];act=B/(slug+'-active.pid');log=B/(slug+'-debug.log')
  live[pid]['pid_files'].append({'path':str(p),'slug':slug,'active_pid_file_exists':act.exists(),'log_tail':log.read_text().splitlines()[-1]if log.exists()else None})
def identify(j):
 pid=j.get('parent_pid');identity=j.get('parent_identity',{})
 start=identity.get('start_ticks',j.get('parent_start_ticks'))
 return pid,start
for p in sorted(L.glob('hol-*-checkpoint.json')):
 try:
  raw=p.read_bytes();j=json.loads(raw);pid,start=identify(j)
  if pid not in live or not isinstance(j.get('baseline_units'),list):continue
  if start is not None and start!=live[pid]['start_ticks']:continue
  passed=j.get('exit_code')==0 or 'passed'in str(j.get('status','')).lower()
  if not passed:continue
  pred=j.get('bootstrap_checkpoint',j.get('bootstrap',j.get('previous_checkpoint',j.get('common_checkpoint'))));predhash=j.get('bootstrap_checkpoint_sha256',j.get('bootstrap_sha256',j.get('previous_checkpoint_sha256',j.get('common_checkpoint_sha256'))));record={'path':str(p.relative_to(R)),'sha256':hashlib.sha256(raw).hexdigest(),'status':j.get('status'),'receipt_start_ticks':start,'exact_start_match':start==live[pid]['start_ticks'],'baseline_unit_count':len(j['baseline_units']),'bootstrap_checkpoint':pred,'bootstrap_checkpoint_sha256':predhash,'scope':j.get('scope'),'kernel_sha256':j.get('kernel_sha256')}
  if pred:
   pp=R/pred
   if not pp.exists():pp=R/'verification'/pred
   if pp.exists():
    pj=json.loads(pp.read_text());pi,ps=identify(pj);ps=ps if ps is not None else j.get('previous_parent_start_ticks',j.get('previous_parent_identity',{}).get('start_ticks'));record['logical_predecessor']={'receipt':str(pp.relative_to(R)),'receipt_sha256':sha(pp),'declared_hash_matches':record['bootstrap_checkpoint_sha256']==sha(pp)if record['bootstrap_checkpoint_sha256']else None,'pid':pi,'start_ticks':ps,'live_pid':pi in live,'live_exact':pi in live and ps is not None and live[pi]['start_ticks']==ps}
  live[pid]['matching_accepted_warm_receipts'].append(record)
 except(json.JSONDecodeError,UnicodeDecodeError,KeyError,TypeError,FileNotFoundError):continue
currents={18869:'Current Forward proof base: next exact sealed stages 17 and 18, then fresh SOURCE_ACTUAL_PASS_GRAPH_INDUCTION.',11540:'Current Parser proof base: queued projection/table typing checks.'}
for pid,e in live.items():
 candidates=e['matching_accepted_warm_receipts'];candidates.sort(key=lambda x:(x['exact_start_match'],x['baseline_unit_count']),reverse=True)
 e['preferred_accepted_receipt']=candidates[0]if candidates else None
 if pid in currents:role=currents[pid]
 elif pid==12103:role='Immediate predecessor of current Forward base; retained idle-boundary verification and approved helper liveness checks currently require it. No separately queued proof.'
 elif pid==68392:role='Immediate predecessor of current Parser base; current independent Parser idle verifier authenticates it. No separately queued proof.'
 elif pid==7771:role='Shared native graph/union fork origin. No currently queued child. Old host-only final helpers can be explicitly re-admitted to a richer descendant before use.'
 else:role='Retained ancestor or older branch, with no currently queued Forward or Parser proof according to lane owners. Sealed artifacts establish lineage; approved helpers may still require process liveness. No release authorized.'
 e['future_replay_role']=role
 if e['preferred_accepted_receipt']:
  rj=json.loads((R/e['preferred_accepted_receipt']['path']).read_text());expected=rj.get('server_source_sha256',rj.get('server_objects',{}).get('.ml'));paths=[]
  if rj.get('server_source'):paths.append(R/rj['server_source'])
  for x in e['pid_files']:
   slug=x['slug'];stem=slug.replace('-','_');paths.extend([Path('/tmp')/('conleche-'+slug)/(stem+'_server.ml'),B/(stem+'_server.ml')])
  found=next((q for q in paths if q.exists()and expected and sha(q)==expected),None)
  if found:
   text=found.read_text();e['authenticated_server_protocol']={'source':str(found),'source_sha256':sha(found),'literal_input_commands':re.findall(r'\|\s*"([^"\n]+)"\s*->',text),'default_forks_child_and_dynlinks':bool('Unix.fork' in text and 'Dynlink.loadfile' in text),'gc_statistics_api_present':bool(re.search(r'Gc\.(?:stat|quick_stat|get)\b',text)),'gc_operations_in_source':re.findall(r'Gc\.[A-Za-z_]+',text),'read_only_gc_stats_command_identified':False}
  else:e['authenticated_server_protocol']={'source_resolved':False,'expected_sha256':expected,'read_only_gc_stats_command_identified':None}
 e['all_observed_pid_files_inactive']=all(not x['active_pid_file_exists']for x in e['pid_files'])
 # Check stability across this read-only scan.
 p=Path('/proc')/str(pid);e['still_same_process_at_end']=p.exists()and int((p/'stat').read_text().rsplit(')',1)[1].split()[19])==e['start_ticks']
 e['children_at_end']=sorted({int(x)for t in(p/'task').iterdir()for x in(t/'children').read_text().split()})if p.exists()else None
mem=status_fields(Path('/proc/meminfo').read_text());cg={}
for n in ['memory.current','memory.max','memory.swap.current','memory.swap.max']:
 p=Path('/sys/fs/cgroup')/n
 if p.exists():cg[n]=p.read_text().strip()
out={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'read_only_inventory_no_process_changes','kernel_sha256':sha(B/'kernel'),'mem_available_kib':int(mem['MemAvailable'].split()[0]),'mem_total_kib':int(mem['MemTotal'].split()[0]),'cgroup':cg,'live_parent_count':len(live),'sum_rss_kib':sum(e['rss_kib']for e in live.values()),'sum_pss_kib':sum(e['pss_kib']for e in live.values()),'sum_private_resident_kib':sum(e['private_resident_kib']for e in live.values()),'sum_swap_kib':sum(e['swap_kib']for e in live.values()),'sum_swap_pss_kib':sum(e['swap_pss_kib']for e in live.values()),'parser_existing_idle_verifier_required_ancestor_pids':[65087,63839,57422,56082,69332,76218,81422,88678,94536,7771,68392],'forward_approved_stage17_requires_all_retained_parent_pids_alive':True,'accounting_limit':'RSS double-counts shared pages; PSS is proportional accounting, not a guarantee of reclaimable memory. Private resident pages are process-local at this snapshot. No proof-state equivalence, checkpoint restoration, termination or restart is authorized by this inventory.','role_evidence':'Current lane coordination: Forward uses union16/18869; Parser uses ProjectionTyping/11540. Parser confirmed older parents have no separately queued proofs and old final01/02 helpers are host-only/unrefreshed. Artifact-lineage dependencies and present helper process-liveness requirements are distinct.','parents':sorted(live.values(),key=lambda e:e['start_ticks'])}
p=L/'hol-retained-parent-memory-inventory-v3.json';assert not p.exists();p.write_text(json.dumps(out,indent=2)+'\n')
print('READ-ONLY INVENTORY',sha(p),'parents',len(live),'availableKiB',out['mem_available_kib'],'PSSKiB',out['sum_pss_kib'],'privateKiB',out['sum_private_resident_kib'])
for e in out['parents']:
 c=e['preferred_accepted_receipt'];print(e['pid'],e['start_ticks'],'PSS',e['pss_kib'],'private',e['private_resident_kib'],'receipt',c['path']if c else 'UNRESOLVED','pred',c.get('logical_predecessor',{}).get('pid')if c else None)
