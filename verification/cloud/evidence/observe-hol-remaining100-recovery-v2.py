"""Finite retained-metadata observation after loss of tool session42729.

This does not run a proof, authenticate a new parent exit, or accept an origin.
It preserves exact metadata bindings for a separately reviewed read-only audit.
"""
import datetime, hashlib, json, os, re, stat
from pathlib import Path

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
B = Path('/workspace/.proof-native/hol-linux-remaining100-v3')
E = Path('/workspace/.proof-native/hol-linux-remaining100-evidence-v3')
O = C/'evidence/hol-remaining100-reconnect-v1'
RUNNER = 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'
REFS, OBS = {}, {}

def require(test, message):
    if not test: raise ValueError(message)

def now(): return datetime.datetime.now(datetime.timezone.utc).isoformat()
def identity(s): return [s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns]
def same(a,b):
    if type(a) is not type(b): return False
    if type(a) is dict: return a.keys()==b.keys() and all(same(a[k],b[k]) for k in a)
    if type(a) is list: return len(a)==len(b) and all(same(x,y) for x,y in zip(a,b))
    return a==b
def parse(raw):
    def pairs(rows):
        value={}
        for key,item in rows:
            require(key not in value,'duplicate JSON key'); value[key]=item
        return value
    def reject(token): raise ValueError('nonfinite JSON constant')
    return json.loads(raw,object_pairs_hook=pairs,parse_constant=reject)

def read(path, expected=None, retain=True):
    p=Path(path)
    require(p.is_absolute() and '..' not in p.parts and str(p)==str(path),'canonical absolute path')
    for parent in reversed(p.parents):
        s=parent.lstat()
        require(stat.S_ISDIR(s.st_mode) and not parent.is_symlink() and parent.resolve(strict=True)==parent,'canonical ancestor')
    before=p.lstat(); ident=identity(before)
    require(stat.S_ISREG(before.st_mode) and before.st_nlink==1 and p.resolve(strict=True)==p,'single-link canonical regular metadata')
    special = (str(p)=='/workspace/.proof-native/hol-linux-remaining100-evidence-v3/20261204T125932-8d2e1aa8b9d540fc9d684d819c72dccc/command.log')
    cap = 145236068 if special else 64*1024*1024
    if special:
        require(not retain and before.st_size==cap and expected=='2923d58b16e4d41bded0b95c0a56db81c6f73265698dd0fc4f7d88b0315519d2','exact large raw log hash-only exception')
    require(before.st_size<=cap,'metadata file exceeds selected cap')
    fd=os.open(p,os.O_RDONLY|os.O_NOFOLLOW); h=hashlib.sha256(); chunks=[]; size=0
    try:
        require(identity(os.fstat(fd))==ident,'opened metadata identity differs')
        while True:
            block=os.read(fd,1024*1024)
            if not block: break
            size+=len(block);require(size<=cap,'metadata read cap');h.update(block)
            if retain: chunks.append(block)
        require(identity(os.fstat(fd))==ident,'metadata descriptor changed')
    finally: os.close(fd)
    require(identity(p.lstat())==ident and p.resolve(strict=True)==p and size==before.st_size,'metadata path changed')
    digest=h.hexdigest(); require(expected is None or digest==expected,'metadata hash mismatch: '+str(p))
    if str(p) in REFS:
        require(REFS[str(p)]==digest and OBS[str(p)]['identity']==ident,'metadata changed across observations')
    REFS[str(p)]=digest;OBS[str(p)]={'bytes':size,'sha256':digest,'identity':ident}
    return b''.join(chunks) if retain else None

def doc(p,h=None): return parse(read(p,h))
def ref(p): return {'path':str(p),'sha256':REFS[str(p)]}
def false_flags(d):
    require(d['proof_acceptance'] is False and d['full_port_complete'] is False,'acceptance flag changed')
def time(s): return datetime.datetime.fromisoformat(s.replace('Z','+00:00'))
def save(p,v):
    with p.open('x') as f:
        json.dump(v,f,indent=2,sort_keys=True,allow_nan=False);f.write('\n');f.flush();os.fsync(f.fileno())

def main():
    out=O/'root-metadata-observation.json';require(not out.exists(),'exclusive observation required')
    read(Path(__file__).absolute())
    read(C/'evidence/observe-hol-remaining100-recovery-v1.py')
    read(O/'observer-v1-failure-collection.json')
    missing=doc(O/'tool-recovery-observations.json')
    require(missing['original_session_id']==42729 and missing['session_retrieval']['result']==
        {'status':'rejected','reason':'write_stdin failed: Unknown process id 42729'},'exact lost-session observation required')
    require(missing['direct_tool_terminal_collected'] is False and missing['parent_exit_reobserved'] is False,'no invented terminal')
    outer=C/'evidence/hol-remaining100-actual-launch-v6'
    for name in ['launch-start.json','outer-session-start.json','preflight.json']:read(outer/name)
    outcome=doc(outer/'outer-outcome.json');false_flags(outcome)
    require(outcome['schema']=='hol_remaining100_actual_outer_outcome_v6' and
        type(outcome['outer_exit_code']) is int and outcome['outer_exit_code']==0 and
        type(outcome['producer_exit_code']) is int and outcome['producer_exit_code']==0 and
        outcome['status']=='producer_exited_zero_not_proof_accepted','retained producer outcome differs')
    planp=C/'remaining100-linux-plan-v3.json'
    doc(planp,'ded34f2e5ebca4530f85a2d726be09531d1e3fe101abc5571d471c9652037ca1')
    launchp=C/'evidence/launch-hol-remaining100-actual-v6.py'
    read(launchp,'e16ad264c9e9fc517bc2f2fb0da75bec5c84b7b12e38595a08296be0cd9a39e8')
    op=doc(C/'remaining100-outer-launch-candidate-v6.json','e2c56629b3509dfe79ed9bd4a89fedfac4af8da3174e80ee9551bc6b57df87b2')
    require(same(outcome['command_argv'],op['argv']),'retained outer command differs')
    resultp=B/'remaining100-result.json';result=doc(resultp,'d3a0cc9c2f831a95e78e5799b311d1cea327546d62966d8c177b2bbac6ea671b')
    require(result['plan_sha256']==REFS[str(planp)] and result['port_proof_acceptance'] is False and
        result['full_port_complete'] is False,'result plan/scope differs')
    ledgerp=B/'remaining100-ledger.json';read(ledgerp,result['ledger_sha256'],retain=False)
    doc(B/'inputs.json');read(Path(outcome['outer_log']),retain=False)
    rows=result['commands'];require(type(rows) is list and len(rows)==106,'exact106 commands')
    attempts=[Path(row['attempt']) for row in rows]
    require(len(set(attempts))==106 and set(E.iterdir())==set(attempts),'exact attempt-directory membership')
    observed=[];last=time(outcome['started_utc'])
    for row,attempt in zip(rows,attempts):
        require(attempt.parent==E and not attempt.is_symlink() and re.fullmatch(r'[0-9]{8}T[0-9]{6}-[0-9a-f]{32}',attempt.name),'exact attempt path')
        rp=attempt/'receipt.json';r=doc(rp,row['receipt_sha256']);false_flags(r)
        require(r['schema']==1 and type(r['exit_code']) is int and r['exit_code']==0 and r['failure'] is None and
            r['status']==row['status']=='command_passed_not_proof_accepted' and
            r['runner_sha256']==row['runner_sha256']==RUNNER,'terminal receipt scope/status')
        require(r['scope']=='command execution evidence only','receipt is execution evidence only')
        for key in ['command','cwd','executable','outputs']:require(same(row[key],r[key]),'result/receipt field differs: '+key)
        require(last<=time(r['started_utc'])<=time(r['finished_utc'])<=time(outcome['finished_utc']),'receipt chronology')
        last=time(r['finished_utc'])
        require(set(r['evidence_files'])=={'admission.json','command.log','final-memory.json','request.json','samples.jsonl'},'exact raw evidence names')
        require({p.name for p in attempt.iterdir()}==set(r['evidence_files'])|{'receipt.json'},'exact raw evidence membership')
        for name,digest in r['evidence_files'].items():read(attempt/name,digest,retain=False)
        request=doc(attempt/'request.json');false_flags(request)
        for key in ['command','cwd','inputs','expected_outputs','executable','runner_sha256','policy','started_utc']:
            require(same(request[key],r[key]),'request/receipt field differs: '+key)
        require(request['status']=='not_started' and request['exit_code'] is None and request['failure'] is None,'initial request is not terminal')
        observed.append({'path':str(rp),'sha256':REFS[str(rp)],'label':row['label'],**{k:r[k] for k in
            ['command','leader','started_utc','finished_utc','status','exit_code']}})
    knownp=outer/'root-known-command-lower-bound-v1.json';known=doc(knownp,'24e7d85d0f4759ea1f70133e1431f6a523d46f34a259e093f30456fe62c97cc6')
    require(len(known['command_receipts'])==8,'known8 count')
    for old in known['command_receipts']:
        matches=[r for r in observed if r['path']==old['path']];require(len(matches)==1,'known receipt absent')
        require(all(same(matches[0][k],old[k]) for k in ['path','sha256','command','leader','started_utc','finished_utc']),'known receipt changed')
    for p,digest in list(REFS.items()):read(p,digest,retain=False)
    save(out,{'schema':'hol_remaining100_root_metadata_observation_v1','issuer':'root','recorded_utc':now(),
        'scope':'retained_metadata_after_lost_tool_session_only','input_refs':REFS,'input_observations':OBS,
        'outer_outcome':ref(outer/'outer-outcome.json'),'producer_result':ref(resultp),'producer_ledger':ref(ledgerp),
        'ordered_command_receipts':observed,'expected_command_count':106,'actual_command_count':106,
        'known_lower_bound':ref(knownp),'all106_receipts_complete':True,'known8_exact_subset':True,
        'receipt_file_membership_complete':True,'all_inputs_reread_unchanged':True,
        'direct_tool_terminal_collected':False,'parent_exit_reobserved':False,'proof_acceptance':False,'full_port_complete':False})
    print(json.dumps({'observation':str(out),'sha256':hashlib.sha256(out.read_bytes()).hexdigest(),
        'bound_metadata_files':len(REFS),'observed_receipts':len(observed),'proof_acceptance':False,'full_port_complete':False}))

if __name__=='__main__': main()
