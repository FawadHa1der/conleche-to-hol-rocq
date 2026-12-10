"""Independent finite metadata verification; no proof execution or artifact use."""
import ast, copy, datetime, hashlib, json, math, os, re, stat, sys
from pathlib import Path

C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
O=C/'evidence/hol-remaining100-reconnect-v1'
DEST=C/'evidence/hol-remaining100-recovery-independent-v1'
OBS_PATH=O/'root-metadata-observation.json'
OBS_SHA='cec0c7461242808665040e1915bb6b6d54dcfb466746690beda5b4135339823b'
REPLAY='/workspace/.proof-native/hol-linux-remaining100-evidence-v3/20261204T125932-8d2e1aa8b9d540fc9d684d819c72dccc/command.log'
REPLAY_SHA='2923d58b16e4d41bded0b95c0a56db81c6f73265698dd0fc4f7d88b0315519d2'
RUNNER='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'
ALLOW, DIRS, HASHES, IDENTITIES = set(),set(),{},{}
CURRENT=None
FORBIDDEN=[]

def insist(v,label):
    if not v: raise ValueError(label)
def same(a,b):
    if type(a) is not type(b):return False
    if type(a) is dict:return set(a)==set(b) and all(same(a[k],b[k])for k in a)
    if type(a) is list:return len(a)==len(b) and all(same(x,y)for x,y in zip(a,b))
    return a==b
def parse(data):
    def object_pairs(pairs):
        out={}
        for key,value in pairs:
            insist(key not in out,'duplicate JSON key');out[key]=value
        return out
    def finite(token):
        value=float(token);insist(math.isfinite(value),'nonfinite JSON number');return value
    def constant(token):raise ValueError('nonfinite JSON literal')
    return json.loads(data.decode('utf-8','strict'),object_pairs_hook=object_pairs,
        parse_float=finite,parse_constant=constant)
def exact(v,fields):insist(type(v) is dict and set(v)==set(fields.split()),'closed object fields')
def int_eq(v,w):insist(type(v) is int and v==w,'exact integer')
def false(v):insist(v is False,'false Boolean required')
def flags(v):false(v['proof_acceptance']);false(v['full_port_complete'])
def stamp(v):
    insist(type(v)is str,'timestamp string');t=datetime.datetime.fromisoformat(v.replace('Z','+00:00'))
    insist(t.utcoffset()==datetime.timedelta(0),'UTC timestamp');return t
def ident(s):return [s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns]
def read(path,digest,keep=False):
    global CURRENT
    raw=str(path);CURRENT=raw;insist(raw in ALLOW,'read outside finite authorization')
    p=Path(raw);insist(p.is_absolute() and str(p)==raw and '..'not in p.parts,'canonical spelling')
    for q in reversed(p.parents):
        s=q.lstat();insist(stat.S_ISDIR(s.st_mode) and not q.is_symlink() and q.resolve(strict=True)==q,'canonical ancestor')
    s=p.lstat();before=ident(s)
    insist(stat.S_ISREG(s.st_mode)and s.st_nlink==1 and p.resolve(strict=True)==p,'regular single-link metadata')
    cap=145236068 if raw==REPLAY else 64*1024*1024
    if raw==REPLAY:insist(not keep and s.st_size==cap and digest==REPLAY_SHA,'exact streamed raw log exception')
    insist(s.st_size<=cap,'metadata size bound')
    fd=os.open(p,os.O_RDONLY|os.O_NOFOLLOW);h=hashlib.sha256();parts=[];count=0
    try:
        insist(ident(os.fstat(fd))==before,'descriptor before')
        while True:
            block=os.read(fd,1024*1024)
            if not block:break
            count+=len(block);insist(count<=cap,'bounded streaming');h.update(block)
            if keep:parts.append(block)
        insist(ident(os.fstat(fd))==before,'descriptor after')
    finally:os.close(fd)
    insist(count==s.st_size and ident(p.lstat())==before and p.resolve(strict=True)==p,'leaf identity after')
    actual=h.hexdigest();insist(actual==digest,'exact metadata digest')
    if raw in IDENTITIES:insist(IDENTITIES[raw]==before,'identity changed between independent passes')
    HASHES[raw]=actual;IDENTITIES[raw]=before
    return b''.join(parts)if keep else None
def doc(path,digest):return parse(read(path,digest,True))
def reference(d):
    exact(d,'path sha256');insist(type(d['path'])is str and type(d['sha256'])is str and re.fullmatch('[0-9a-f]{64}',d['sha256']),'descriptor types')
    return d['path'],d['sha256']
def hook(event,args):
    if event=='open':
        p=args[0]
        if type(p)is int:return
        raw=os.fspath(p);raw=os.fsdecode(raw)
        writing=bool(args[2]&(os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC))
        allowed=raw in ALLOW if not writing else str(Path(raw).parent)==str(DEST/'run-v1')
        if not allowed:FORBIDDEN.append({'event':event,'path':raw});raise RuntimeError('unauthorized file operation')
    elif event in ('os.listdir','os.scandir'):
        raw=os.fsdecode(os.fspath(args[0]));insist(raw in DIRS,'directory enumeration outside exact attempts')
    elif event.startswith(('subprocess.','socket.'))or event in ('os.system','os.fork','os.posix_spawn','fcntl.flock','fcntl.lockf'):
        FORBIDDEN.append({'event':event});raise RuntimeError('prohibited process/network/lock operation')

def observation_check(d):
    exact(d,'schema issuer recorded_utc scope input_refs input_observations outer_outcome producer_result producer_ledger ordered_command_receipts expected_command_count actual_command_count known_lower_bound all106_receipts_complete known8_exact_subset receipt_file_membership_complete all_inputs_reread_unchanged direct_tool_terminal_collected parent_exit_reobserved proof_acceptance full_port_complete')
    insist(d['schema']=='hol_remaining100_root_metadata_observation_v1'and d['issuer']=='root'and
        d['scope']=='retained_metadata_after_lost_tool_session_only','observation authority/scope')
    stamp(d['recorded_utc']);int_eq(d['expected_command_count'],106);int_eq(d['actual_command_count'],106)
    insist(type(d['ordered_command_receipts'])is list and len(d['ordered_command_receipts'])==106,'106 observations')
    insist(type(d['input_refs'])is dict and len(d['input_refs'])==652 and set(d['input_observations'])==set(d['input_refs']),'652 exact metadata refs')
    for k in ['all106_receipts_complete','known8_exact_subset','receipt_file_membership_complete','all_inputs_reread_unchanged']:insist(d[k]is True,'explicit completed metadata assertion')
    for k in ['direct_tool_terminal_collected','parent_exit_reobserved','proof_acceptance','full_port_complete']:false(d[k])

def receipt_check(row,recipe,r,request,observed,previous,finished,policy):
    int_eq(r['schema'],1);int_eq(r['exit_code'],0);flags(r);flags(request)
    insist(r['status']==row['status']=='command_passed_not_proof_accepted'and r['failure']is None,'completed receipt')
    insist(r['scope']=='command execution evidence only'and r['runner_sha256']==row['runner_sha256']==RUNNER,'runner execution scope')
    insist(row['label']==recipe['label']and same(row['command'],recipe['command']),'exact frozen recipe order and command')
    for k in ['command','cwd','executable','outputs']:insist(same(row[k],r[k]),'result/receipt '+k)
    insist(same(r['expected_outputs'],recipe['outputs']) and set(r['outputs'])==set(recipe['outputs']),'output metadata coverage')
    for k in ['command','cwd','inputs','expected_outputs','executable','runner_sha256','policy','started_utc']:insist(same(request[k],r[k]),'request/receipt '+k)
    insist(request['status']=='not_started'and request['exit_code']is None and request['failure']is None,'initial request remains initial')
    compact=json.dumps(r['inputs'],sort_keys=True,separators=(',',':'),allow_nan=False).encode()
    insist(hashlib.sha256(compact).hexdigest()==row['inputs_sha256'],'result input-map digest')
    int_eq(r['policy']['timeout_seconds'],recipe['seconds'])
    for k in ['reserve_bytes','rss_cap_bytes']:int_eq(r['policy'][k],policy[k])
    insist(same(r['policy']['sampling_seconds'],policy['sampling_seconds']),'sampling metadata')
    start,end=stamp(r['started_utc']),stamp(r['finished_utc']);insist(previous<=start<=end<=finished,'serial receipt chronology')
    leader=r['leader'];insist(type(leader)is dict,'leader metadata')
    for k in ['pid','ppid','pgrp','start_ticks']:insist(type(leader[k])is int and leader[k]>0,'positive integer leader identity')
    insist(leader['pid']==leader['pgrp'],'own command process group')
    exact(observed,'path sha256 label command leader started_utc finished_utc status exit_code')
    insist(observed['path']==str(Path(row['attempt'])/'receipt.json')and observed['sha256']==row['receipt_sha256']and observed['label']==row['label'],'observed descriptor/label')
    for k in ['command','leader','started_utc','finished_utc','status','exit_code']:insist(same(observed[k],r[k]),'observed receipt '+k)
    return end

def known_check(known,observed):
    insist(known['schema']=='hol_remaining100_root_recorded_command_lower_bound_v1','known schema');int_eq(known['session_id'],42729)
    int_eq(known['actual_recorded_commands_at_least'],8);flags(known)
    insist(known['partial_observation_not_terminal_collection_or_complete_receipt_list']is True and
        known['precommand_zero_receipt_description_incompatible_with_observed_history']is True,'known lower-bound limits')
    insist(type(known['command_receipts'])is list and len(known['command_receipts'])==8,'known8 count')
    seen=set()
    for k in known['command_receipts']:
        insist(k['path']not in seen,'duplicate known receipt');seen.add(k['path'])
        matches=[x for x in observed if x['path']==k['path']];insist(len(matches)==1,'known8 exact subset')
        insist(all(same(matches[0][f],k[f])for f in ['path','sha256','command','leader','started_utc','finished_utc']),'known metadata exact')

def main():
    global ALLOW,DIRS
    initial=OBS_PATH.read_bytes();insist(hashlib.sha256(initial).hexdigest()==OBS_SHA,'root observation hash')
    observation=parse(initial);observation_check(observation)
    extras={str(O/'observer-v2-source-delta.json'):'0ead505582facce4acfacb240c89255c1b7ddc5bbb2d95663fc6e49dcae46d6f',
        str(O/'observer-v2-collection.json'):'49989e96a7bc7a905de1f104629d236570989ab73179a7fc9791de44bf97e34a'}
    ALLOW=set(observation['input_refs'])|{str(OBS_PATH)}|set(extras)|{str(Path(__file__).absolute())}
    allrefs=dict(observation['input_refs'],**extras);allrefs[str(OBS_PATH)]=OBS_SHA
    selfsha=hashlib.sha256(Path(__file__).read_bytes()).hexdigest();allrefs[str(Path(__file__).absolute())]=selfsha
    attemptdirs={str(Path(r['path']).parent)for r in observation['ordered_command_receipts']}
    evid='/workspace/.proof-native/hol-linux-remaining100-evidence-v3';DIRS=attemptdirs|{evid}
    (DEST/'run-v1').mkdir(exist_ok=False)
    sys.addaudithook(hook)
    for p,h in allrefs.items():read(p,h)
    for p,v in observation['input_observations'].items():
        exact(v,'bytes identity sha256');insist(v['sha256']==HASHES[p]and v['identity']==IDENTITIES[p]and v['bytes']==IDENTITIES[p][4],'root/current finite metadata identity')
    obs=doc(OBS_PATH,OBS_SHA)
    outcome=doc(*reference(obs['outer_outcome']));result=doc(*reference(obs['producer_result']))
    require_ledger=reference(obs['producer_ledger']);insist(result['ledger_sha256']==require_ledger[1],'ledger hash binding only')
    false(result['port_proof_acceptance']);false(result['full_port_complete'])
    planp=str(C/'remaining100-linux-plan-v3.json');plan=doc(planp,allrefs[planp])
    int_eq(plan['command_count'],106);int_eq(plan['compile_count'],103);insist(len(plan['recipe'])==106,'frozen recipe count')
    insist(result['plan_sha256']==allrefs[planp]and result['status']=='fresh_remaining100_exact516_exports_and_state_extension_passed','retained result claim')
    flags(outcome);int_eq(outcome['outer_exit_code'],0);int_eq(outcome['producer_exit_code'],0)
    insist(outcome['schema']=='hol_remaining100_actual_outer_outcome_v6'and outcome['status']=='producer_exited_zero_not_proof_accepted','retained outcome claim')
    op=str(C/'remaining100-outer-launch-candidate-v6.json');outerplan=doc(op,allrefs[op]);insist(same(outcome['command_argv'],outerplan['argv']),'outer planned command')
    missingp=str(O/'tool-recovery-observations.json');missing=doc(missingp,allrefs[missingp]);flags(missing)
    int_eq(missing['original_session_id'],42729);false(missing['direct_tool_terminal_collected']);false(missing['parent_exit_reobserved'])
    insist(same(missing['session_retrieval'],{'tool':'write_stdin','arguments':{'session_id':42729,'chars':'','yield_time_ms':1000,'max_output_tokens':2000},
        'result':{'status':'rejected','reason':'write_stdin failed: Unknown process id 42729'}}),'exact failed tool retrieval without exit')
    collected=doc(O/'observer-v2-collection.json',extras[str(O/'observer-v2-collection.json')])
    insist(collected['terminal']['tool']=='write_stdin','observer was explicitly collected');int_eq(collected['terminal']['tool_result']['exit_code'],0)
    terminal=parse(collected['terminal']['tool_result']['output'].encode());insist(terminal['sha256']==OBS_SHA,'observer result binding');int_eq(terminal['observed_receipts'],106)
    rows=result['commands'];insist(type(rows)is list and len(rows)==106,'result106')
    expected_dirs={row['attempt']for row in rows};insist(len(expected_dirs)==106 and expected_dirs==attemptdirs,'unique exact attempts')
    insist({str(p)for p in Path(evid).iterdir()}==expected_dirs,'complete evidence directory membership')
    previous=stamp(outcome['started_utc']);finished=stamp(outcome['finished_utc']);leaders=[];first=None
    for row,recipe,observed in zip(rows,plan['recipe'],obs['ordered_command_receipts']):
        directory=Path(row['attempt']);insist(directory.parent==Path(evid)and re.fullmatch('[0-9]{8}T[0-9]{6}-[0-9a-f]{32}',directory.name),'attempt path grammar')
        insist(stat.S_ISDIR(directory.lstat().st_mode)and not directory.is_symlink(),'real attempt directory')
        rp=str(directory/'receipt.json');insist(allrefs[rp]==row['receipt_sha256'],'receipt digest in result and observation')
        r=doc(rp,allrefs[rp]);qp=str(directory/'request.json');request=doc(qp,allrefs[qp])
        if first is None:first=copy.deepcopy((row,recipe,r,request,observed,previous,finished,plan['resource_policy']))
        previous=receipt_check(row,recipe,r,request,observed,previous,finished,plan['resource_policy']);leaders.append(r['leader'])
        expected={'admission.json','command.log','final-memory.json','request.json','samples.jsonl'}
        insist(set(r['evidence_files'])==expected and {p.name for p in directory.iterdir()}==expected|{'receipt.json'},'exact raw evidence membership')
        insist(all(allrefs[str(directory/name)]==h for name,h in r['evidence_files'].items()),'raw files digest-bound by receipt')
    insist(len({x['pgrp']for x in leaders})==106,'unique command groups')
    known=doc(*reference(obs['known_lower_bound']));known_check(known,obs['ordered_command_receipts'])
    cases=[]
    def case(name,thunk,ok):
        passed=False
        try:thunk();passed=True
        except (ValueError,KeyError,TypeError,IndexError):pass
        insist(passed==ok,'independent fixture failed: '+name);cases.append({'name':name,'expected_accept':ok,'passed':True})
    case('actual first receipt predicate',lambda:receipt_check(*first),True)
    def mutate_receipt(key,value):
        v=copy.deepcopy(first);v[2][key]=value;return lambda:receipt_check(*v)
    for k,v in [('exit_code',False),('exit_code',1),('proof_acceptance',True),('status','command_failed'),('failure',{}),('runner_sha256','0'*64),('command',[]),('cwd','/tmp'),('outputs',{}),('scope','proof accepted')]:
        case('receipt mutation '+k,mutate_receipt(k,v),False)
    for key,value in [('direct_tool_terminal_collected',True),('parent_exit_reobserved',True),('actual_command_count',True),('all106_receipts_complete',1),('full_port_complete',True)]:
        v=copy.deepcopy(obs);v[key]=value;case('observation mutation '+key,lambda v=v:observation_check(v),False)
    for label,field,value in [('integer/float leader','leader',dict(first[2]['leader'],pid=float(first[2]['leader']['pid']))),('future timestamp','finished_utc','2099-01-01T00:00:00+00:00')]:
        case(label,mutate_receipt(field,value),False)
    for i in range(8):
        changed=copy.deepcopy(obs['ordered_command_receipts']);target=next(x for x in changed if x['path']==known['command_receipts'][i]['path']);target['sha256']='0'*64
        case('known receipt hash '+str(i),lambda changed=changed:known_check(known,changed),False)
    case('known lower bound intact',lambda:known_check(known,obs['ordered_command_receipts']),True)
    for raw in [b'{"x":1,"x":2}',b'{"x":NaN}',b'{"x":1e999}',b'\xff']:
        case('strict JSON '+raw.hex(),lambda raw=raw:parse(raw),False)
    for p,h in allrefs.items():read(p,h)
    insist(not FORBIDDEN,'prohibited access attempts')
    summary={'schema':'hol_remaining100_recovery_independent_finite_metadata_checks_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'checked_files':HASHES,'finite_input_identities':IDENTITIES,'root_input_refs_verified':652,'receipt_count':106,'known_receipts':8,
        'exact_recipe_rows_and_policies_verified':106,'exact_raw_evidence_files':636,'both_independent_stream_hash_passes_completed':True,
        'raw_logs_and_theorem_ledger_never_decoded':True,'declared_command_input_output_files_not_opened':True,
        'no_command_reexecution_or_parent_exit_reobservation':True,'independent_cases':cases,'prohibited_access_attempts':FORBIDDEN,
        'proof_acceptance':False,'full_port_complete':False}
    with (DEST/'run-v1/result.json').open('x')as f:json.dump(summary,f,sort_keys=True,indent=2,allow_nan=False);f.write('\n')
    print(json.dumps({'checked_files':len(HASHES),'receipts':106,'known_receipts':8,'pure_cases':len(cases),'prohibited_accesses':len(FORBIDDEN),'proof_acceptance':False,'full_port_complete':False}))

if __name__=='__main__':
    try:main()
    except BaseException as e:
        p=DEST/'run-v1/failure.json'
        if p.parent.exists()and not p.exists():
            with p.open('x')as f:json.dump({'current_input':CURRENT,'exception':type(e).__name__+': '+str(e),'checked_files_so_far':len(HASHES),'prohibited_access_attempts':FORBIDDEN,'proof_acceptance':False,'full_port_complete':False},f,sort_keys=True,indent=2)
        raise
