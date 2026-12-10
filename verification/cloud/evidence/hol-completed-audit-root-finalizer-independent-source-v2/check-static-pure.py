"""Static source plus fictional projection/absence checks only. No main or scan."""
import ast,builtins,copy,datetime,hashlib,json,re,symtable
from pathlib import Path,PurePosixPath
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');E=C/'evidence'
pins={str(E/'finalize-hol-completed-audit-root-v1.py'):'26b0543829ac5e27df8daf5d7d34d6395e1f3abdb7a862d1f3ff94283ec7fab4',
 str(E/'finalize-hol-completed-audit-root-v2.py'):'a60cd81b13389496e7f76b0fcc0067334ea74c2e75fdfd781a6e836db6a0cd6e',
 str(E/'hol-completed-audit-root-finalizer-v2-delta.diff'):'4cd14dfbceed0ceb6dd0d3564c9fc17e8ac33f483d5d54ccbabdb592c13d1fbf',
 str(E/'guard-hol-remaining100-completed-audit-v3.py'):'78662532b88691c4624dbd4f79e421cf3078fb819d2d102100dd5e5a4738d902',
 str(E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py'):'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3',
 str(E/'hol-remaining100-completed-audit-post-capture-source-v2/capture.py'):'9edcbffa5b4b3e8fb6b82f2a979a614c5701cd0a0e70c336cd076d86e43c9398',
 str(E/'hol-remaining100-completed-audit-post-capture-source-v2/actual-peer-contract.py'):'cecc6f5d7411360bbdab66878b6b3ecdc483088f4e403e5a49352f283bcea6d3'}
sources={p:Path(p).read_bytes() for p in pins};checks=[]
def check(name,value):
 if not value:raise AssertionError(name)
 checks.append({'name':name,'passed':True})
def refuses(name,call):
 try:call()
 except Exception:checks.append({'name':name,'passed':True});return
 raise AssertionError(name+': unexpectedly accepted')
for p,h in pins.items():check('pin '+Path(p).name,hashlib.sha256(sources[p]).hexdigest()==h)
source=sources[str(E/'finalize-hol-completed-audit-root-v2.py')];text=source.decode();tree=ast.parse(source)
main=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='main')
body=next(n.body for n in main.body if isinstance(n,ast.Try))
names=ast.literal_eval(next(n.value for n in body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='names' for t in n.targets)))
gtree=ast.parse(sources[str(E/'guard-hol-remaining100-completed-audit-v3.py')])
nodes=[n for n in gtree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef)) and n.name in names]
check('exact12 scanner source closure',{n.name for n in nodes}==names and len(names)==12)
table=symtable.symtable(ast.unparse(ast.Module(body=nodes,type_ignores=[])),'<scanner-source>','exec');free=set()
def gather(block):
 for s in block.get_symbols():
  if s.is_global() and s.is_referenced():free.add(s.get_name())
 for child in block.get_children():gather(child)
gather(table)
check('scanner globals complete',not(free-names-{'Path','datetime','re'}-set(dir(builtins))))
# Compile only pure validation definitions; do not even define the actual scanner here.
pure_names=names-{'scan_groups','parse_fresh_proc_stat','GroupScanRefusal','utc'}
pure={'Path':PurePosixPath,'datetime':datetime,'re':re}
exec(compile(ast.Module(body=[n for n in nodes if n.name in pure_names],type_ignores=[]),'<pure-frozen-absence-functions>','exec'),pure)
same=lambda a,b:json.dumps(a,sort_keys=True,separators=(',',':'),allow_nan=False)==json.dumps(b,sort_keys=True,separators=(',',':'),allow_nan=False)
leaders=[{'pid':1000+i,'pgrp':1000+i,'ppid':5,'start_ticks':10000+i,'rss_bytes':0,'state':'R'} for i in range(234)]
pids=list(range(2,18));parts=['0']*50;parts[0]='S';parts[1]='1';parts[2]='9000';parts[3]='9000';parts[19]='9999'
row={'pid':9001,'ppid':1,'pgrp':9000,'start_ticks':9999,'state':'S','raw_stat':'9001 (fictional) '+' '.join(parts)+'\n'}
absence={'schema':'hol_remaining100_completed_audit_root_absence_v3','started_utc':'2030-01-01T00:00:02Z','finished_utc':'2030-01-01T00:00:03Z',
 'leaders':leaders,'groups':[x['pgrp'] for x in leaders],'observations':[row],'members':[],'errors':[],'disappeared':[],
 'all_known_launcher_pids':pids,'source':{'fictional':True},'proof_acceptance':False,'full_port_complete':False}
start=pure['timestamp']('2030-01-01T00:00:01Z');end=pure['timestamp']('2030-01-01T00:00:04Z')
validate=lambda value:pure['validate_absence'](value,leaders,pids,start,end,same)
validate(absence);check('fictional234+16 supported rich absence',True)
for label,mutate in {
 'wrong supported schema':lambda x:x.update(schema='unknown'),
 'missing group':lambda x:x['groups'].pop(),
 'known member':lambda x:x['members'].append(row),
 'parse failure':lambda x:x['errors'].append({'fictional':True}),
 'disappeared PID':lambda x:x['disappeared'].append(7),
 'empty observations':lambda x:x.update(observations=[]),
 'raw mismatch':lambda x:x['observations'][0].update(start_ticks=1),
 'extra proc field':lambda x:x['observations'][0].update(extra=True),
 'extra leader field':lambda x:x['leaders'][0].update(extra=True),
 'stale scan':lambda x:x.update(started_utc='2029-01-01T00:00:00Z'),
 'proof flag':lambda x:x.update(proof_acceptance=True),
}.items():
 value=copy.deepcopy(absence);mutate(value);refuses(label,lambda value=value:validate(value))
# The exact source projection assignment/update/assertion, over fictional checked absence.
projection_index=next(i for i,n in enumerate(body) if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='projection' for t in n.targets))
projection_nodes=body[projection_index:projection_index+3]
check('projection slice contains no write',not any(isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id=='write' for n in ast.walk(ast.Module(body=projection_nodes,type_ignores=[]))))
def need(value,message):
 if not value:raise ValueError(message)
context={'copy':copy,'absence':absence,'pids':pids,'need':need}
exec(compile(ast.Module(body=projection_nodes,type_ignores=[]),'<frozen-pure-projection>','exec'),context)
projection=context['projection'];keys=set('schema issuer started_utc finished_utc leaders groups required_absent_pids observations members errors disappeared proof_acceptance full_port_complete'.split())
check('exact13 V7 projection',set(projection)==keys)
check('projection full fields identical',all(same(projection[k],absence[k]) for k in ('started_utc','finished_utc','leaders','groups','observations','members','errors','disappeared')))
check('projection canonical16 controls',projection['required_absent_pids']==pids)
check('projection cannot mutate rich leaders',projection['leaders'] is not absence['leaders'] and projection['leaders'][0] is not absence['leaders'][0])
refuses('V7 projection is not guard-supported schema',lambda:validate(projection))
node=next(n for n in body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='disposition' for t in n.targets))
keys29=[ast.literal_eval(k) for k in node.value.keys]
template_path=E/'hol-remaining100-completed-audit-post-source-v2/root-disposition.inert.json';template=json.loads(template_path.read_text());pins[str(template_path)]=hashlib.sha256(template_path.read_bytes()).hexdigest()
check('exact29 literal disposition',len(keys29)==len(set(keys29))==29 and set(keys29)==set(template))
field={ast.literal_eval(k):v for k,v in zip(node.value.keys,node.value.values)}
check('root29 retains full rich absence',isinstance(field['post_terminal_absence'],ast.Name) and field['post_terminal_absence'].id=='absence_ref')
for k,v in {'original_transport_gap_preserved':True,'original_tool_terminal_collected':False,'original_parent_exit_reobserved':False,
 'new_audit_tool_terminal_collected':True,'new_audit_tool_exit_code':0,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False,'all_jobs_since_audit_listed':True}.items():
 check('literal boundary '+k,ast.literal_eval(field[k]) is v if type(v)is bool else type(ast.literal_eval(field[k]))is int and ast.literal_eval(field[k])==v)
check('initial V7 has empty intervening jobs',ast.literal_eval(field['later_jobs'])==[])
check('raw successful scan saved before knownPID refusal',text.index("raw_scan_ref = write(")<text.index("need(not any(row['pid'] in pids"))
check('guard scan failure is retained',"write(OUT / 'failed-post-peer-absence.json', error.report)" in text)
check('final observation binds all three absence records',all(t in text for t in ("'fresh_absence':absence_ref","'raw_scan':raw_scan_ref","'post_peer_absence_v7':projection_ref")))
markers=['identities = capture.finish()',"absence = guard['scan_groups'](leaders)","guard['validate_absence'](absence",'projection = {key:','disposition = {',"write(OUT / 'root-finalization-observation.json'",'final_ref = write(DISPOSITION, disposition)']
position=0
for marker in markers:position=text.index(marker,position)+len(marker)
check('finite rehash scan rich validation projection observation disposition order',True)
for forbidden in ('Popen','subprocess','execv','os.system','git '):check('no job launch '+forbidden,forbidden not in text)
print(json.dumps({'schema':'hol_completed_audit_finalizer_static_pure_checks_v2','status':'passed','case_count':len(checks),'checks':checks,
 'checked_source_files':pins,'actual_main_executed':False,'actual_metadata_read':False,'process_scan_performed':False,
 'scope':'source, AST closure and fictional pure absence/projection checks only','proof_acceptance':False,'full_port_complete':False},indent=2,sort_keys=True))
