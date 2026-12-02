"""Read-only external sample; never compiles, writes a queue, or authorizes a build.
This precedes a separate helper invocation. Its measurement is NOT the helper's
later authoritative initial/per-command admission or runtime guard sample.
"""
from pathlib import Path
import datetime,hashlib,json,re,subprocess,time
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
p=L/'hol-native-relational11-external-observation-before-v3-admission2.json'
assert not p.exists()
rows=[]
for cmd in [['/usr/bin/vm_stat'],['/usr/bin/memory_pressure','-Q']]:
 before=datetime.datetime.now(datetime.timezone.utc).isoformat();start=time.monotonic()
 c=subprocess.run(cmd,text=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=10,check=False)
 rows.append(dict(command=cmd,started_utc=before,seconds=round(time.monotonic()-start,6),exit_code=c.returncode,stdout=c.stdout,stderr=c.stderr))
assert all(x['exit_code']==0 for x in rows)
v=rows[0]['stdout'];q=rows[1]['stdout'];page=int(re.search(r'page size of (\d+) bytes',v).group(1));count=int(re.search(r'^Pages free:\s+(\d+)\.',v,re.M).group(1))
d=dict(status='external_read_only_observation_not_helper_admission',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),commands=rows,derived_actual_free_kib=count*page//1024,derived_pressure_free_percent=int(re.search(r'free percentage: (\d+)%',q).group(1)),scope='Separate earlier raw observation only. No build decision or memory guard result is inferred; the unchanged v3 helper performs its own later checks after hashing all pinned inputs.',compiler_proof_or_queue_action=False)
with p.open('x') as f:json.dump(d,f,indent=2);f.write('\n')
print(json.dumps({'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'external_actual_free_kib':d['derived_actual_free_kib'],'external_pressure_free_percent':d['derived_pressure_free_percent']}))
