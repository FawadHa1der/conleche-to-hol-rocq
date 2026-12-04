"""Root collection of the HOL100 pre-command failure; no proof execution."""
import datetime, hashlib, json, os, runpy
from pathlib import Path
C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
OUT = C/'evidence/hol-remaining100-actual-launch-v5'
checks = {}
def checked(path, expected=None):
    path = Path(path)
    data = path.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    if expected is not None and digest != expected: raise RuntimeError(str(path))
    checks[str(path)] = digest
    return data
def read(path, expected=None): return json.loads(checked(path, expected))
def save(name, value):
    with (OUT/name).open('x') as f:
        json.dump(value,f,indent=2,sort_keys=True); f.write('\n')
collection = read(OUT/'outer-session-collection.json')
outcome = read(OUT/'outer-outcome.json')
start = read(OUT/'launch-start.json')
if collection['session_id'] != 18897 or type(collection['tool_result']['exit_code']) is not int or collection['tool_result']['exit_code'] != 1: raise RuntimeError('collection')
if json.loads(collection['tool_result']['output']) != outcome or outcome['status'] != 'producer_failed' or outcome['producer_exit_code'] != 1: raise RuntimeError('outcome')
log = checked(outcome['outer_log'])
if b'ValueError: unrecorded selected-toolchain artifact' not in log: raise RuntimeError('failure')
checked(C/'rebuild_hol_remaining100_v2.py','572038866784027b717091ae66103c4bde36f55113b48d0e8606e5df9665b93d')
checked(C/'hol_remaining100_evidence_v2.py')
parser = C/'evidence/launch-hol-remaining100-actual-v5.py'
checked(parser,'0a4aa21c75c20a38c235bb9a3f2c2a5040aa862b3bc5899db0352e049a8eaef7')
ns = runpy.run_path(str(parser),run_name='root_collection_definitions_only')
leaders=[]
for name in ['persistent-string-promotion-actual-launch-v1/failed-all-groups-absence.json','persistent-string-promotion-actual-launch-v2/failed-all-groups-absence.json','failed-main-prefix1713-preparation-actual-v1/post-terminal-group-absence.json','native-conagua-default-actual-launch-v1/post-terminal-group-absence.json']:
    d=read(C/'evidence'/name)
    if any(d[k] for k in ('members','errors','disappeared')): raise RuntimeError('old absence')
    leaders.extend([v['leader'] for v in d['leaders']] if 'leaders' in d else [d['leader']])
    for row in d['observations']:
        parsed=ns['parse_proc_stat'](str(row['pid']),row['raw_stat'])
        if any(parsed[k]!=row[k] for k in ('pid','pgrp','start_ticks','state')): raise RuntimeError('old raw row')
try: scan=ns['scan_groups'](leaders)
except ns['GroupScanRefusal'] as e:
    save('post-terminal-scan-refusal.json',e.report);raise
if start['launcher_pid'] in [v['pid'] for v in scan['observations']]: raise RuntimeError('launcher still present')
absent=['/workspace/.proof-native/hol-linux-remaining100-v2','/workspace/.proof-native/hol-linux-remaining100-evidence-v2']
if any(os.path.lexists(p) for p in absent): raise RuntimeError('unexpected HOL output tree')
scan.update(schema='hol_remaining100_precommand_failure_terminal_absence_v1',leaders=leaders,launcher_pid=start['launcher_pid'],launcher_pid_absent=True,hol_child_group_identity=None,hol_child_group_identity_not_recorded=True,proof_acceptance=False,full_port_complete=False)
save('post-terminal-group-absence.json',scan)
with (OUT/'failed-outer.log').open('xb') as f:f.write(log)
record={'schema':'hol_remaining100_root_precommand_failure_observation_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_files':checks,'session_id':18897,'outer_exit_code':1,'failure':'unrecorded selected-toolchain artifact','failure_phase':'prepare/predecessor before build mkdir and before guarded command loop','actual_recipe_commands_started':0,'expected_recipe_commands':106,'absent_build_and_evidence_paths':absent,'proof_receipt_created':False,'interpretation':'No remaining100 compiler or HOL execution. Subprocess.call returned1 and collected outer exit1; launcher PID absent. No HOL child group identity was recorded; none is invented. Historical groups separately rescanned.','proof_acceptance':False,'full_port_complete':False}
save('root-failure-observation.json',record)
print(json.dumps({'record':str(OUT/'root-failure-observation.json'),'sha256':hashlib.sha256((OUT/'root-failure-observation.json').read_bytes()).hexdigest(),'groups':len(scan['groups']),'raw_rows':len(scan['observations'])}))
