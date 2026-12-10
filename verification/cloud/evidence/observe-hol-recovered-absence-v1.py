"""Fresh finite group/launcher absence after independent recovery review.
Read-only observation, not a proof/archive job or assertion about the lost exit.
"""
import ast, datetime, hashlib, json, os, re, sys
from pathlib import Path

C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
O=C/'evidence/hol-remaining100-reconnect-v1'
REFS={}
def require(v,m):
    if not v:raise ValueError(m)
def read(p,h=None):
    p=Path(p);b=p.read_bytes();s=hashlib.sha256(b).hexdigest()
    require(h is None or s==h,'input hash differs: '+str(p));REFS[str(p)]=s;return b
def doc(p,h=None):return json.loads(read(p,h))
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def save(p,v):
    with p.open('x')as f:
        json.dump(v,f,indent=2,sort_keys=True,allow_nan=False);f.write('\n');f.flush();os.fsync(f.fileno())

def main():
    require(len(sys.argv)==3,'exact independent review path and SHA required')
    peerpath=Path(sys.argv[1]);peer=doc(peerpath,sys.argv[2])
    require(peer['schema']=='hol_remaining100_independent_recovery_review_v1' and
        peer['source_review_passed'] is True and peer['blocking_findings']==[] and
        peer['direct_tool_terminal_collected'] is False and peer['parent_exit_reobserved'] is False and
        peer['admission_scope']=='independent_read_only_completed_auditor_only' and
        peer['proof_acceptance'] is False and peer['full_port_complete'] is False,'bounded peer review required')
    mp=O/'root-metadata-observation.json'
    m=doc(mp,'cec0c7461242808665040e1915bb6b6d54dcfb466746690beda5b4135339823b')
    require(peer['root_metadata_observation']=={'path':str(mp),'sha256':REFS[str(mp)]},'peer binds another observation')
    bp=C/'evidence/hol-remaining100-root-activation-v6/fresh-root-absence.json'
    base=doc(bp,'e3d9373a9c64dc44b150f26048b787fea09073e0c3b83098ed19d4c376a9d617')
    leaders=base['leaders']+[row['leader']for row in m['ordered_command_receipts']]
    require(len(base['leaders'])==124 and len(leaders)==230 and len({r['pgrp']for r in leaders})==230,'exact230 distinct groups')
    names=['failed-main-prefix1713-execute-actual-v2','hol-remaining100-actual-launch-v5',
        'hol-remaining100-actual-launch-v6','native-conagua-failure-preservation-actual-launch-v4',
        'persistent-string-promotion-actual-launch-v2','persistent-string-promotion-actual-launch-v3',
        'persistent-string-promotion-generation3-preservation-actual-v1']
    pids=[]
    for name in names:
        value=doc(C/'evidence'/name/'launch-start.json')
        pid=value['launcher_pid'];require(type(pid)is int and pid>0,'positive known launcher PID');pids.append(pid)
    parents={row['leader']['ppid']for row in m['ordered_command_receipts']}
    require(parents=={230422},'actual producer parent identity differs')
    pids=sorted(set(pids)|parents)
    require(230419 in pids,'outer launcher absent from known list')
    sourcepath=C/'evidence/launch-hol-remaining100-actual-v6.py'
    source=read(sourcepath,'e16ad264c9e9fc517bc2f2fb0da75bec5c84b7b12e38595a08296be0cd9a39e8')
    names={'require','integer','utc','GroupScanRefusal','parse_fresh_proc_stat','scan_groups'}
    nodes=[n for n in ast.parse(source).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name in names]
    require({n.name for n in nodes}==names,'exact inherited scanner definitions')
    ns={'datetime':datetime,'Path':Path,'re':re}
    exec(compile(ast.Module(body=nodes,type_ignores=[]),str(sourcepath),'exec',dont_inherit=True,optimize=0),ns)
    read(Path(__file__).absolute())
    # Finish all input reads before the fresh scan; no provenance callback follows.
    for p,h in list(REFS.items()):read(p,h)
    try:
        scan=ns['scan_groups'](leaders)
        require(all(row['pid']not in pids for row in scan['observations']),'known launcher or producer remains')
        require(datetime.datetime.fromisoformat(peer['recorded_utc'])<=datetime.datetime.fromisoformat(scan['started_utc']),
            'absence precedes peer review')
    except BaseException as error:
        save(O/'fresh-root-absence-failure-v1.json',{'schema':'hol_remaining100_recovery_absence_failure_v1',
            'recorded_utc':now(),'error':type(error).__name__+': '+str(error),
            'scan':getattr(error,'report',locals().get('scan')),'input_refs':REFS,
            'proof_acceptance':False,'full_port_complete':False})
        raise
    value={'schema':'hol_remaining100_recovered_root_absence_v1',**scan,'leaders':leaders,
        'all_known_launcher_pids':pids,'known_producer_pid':230422,'input_refs':REFS,
        'independent_recovery_review':{'path':str(peerpath),'sha256':sys.argv[2]},
        'proof_acceptance':False,'full_port_complete':False}
    p=O/'fresh-root-absence.json';save(p,value)
    print(json.dumps({'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),
        'groups':len(leaders),'raw_observations':len(scan['observations']),'known_pids':pids,
        'proof_acceptance':False,'full_port_complete':False}))

if __name__=='__main__':main()
