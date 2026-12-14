"""Extend prior pure tests with rehashed cross-stage declared-map conflicts."""
from pathlib import Path
import ast,hashlib
O=Path(__file__).parent.resolve();s=(O/'test_staged02.py').read_text()
s=s.replace("source=O/'build.draft02.py'","source=O/'build.draft03.py'").replace('d7443e0ce3189d297b2e8f496cbd61333860052f5c9d1672c2f8ba80a5c96a16','087c1d68b99a85766c0a03f0abae0d74f4e6f92575b2f3df120d132851fd9903').replace("O/'staged02-test-results.json'","O/'staged03-test-results.json'")
needle="result={'schema':'promotion_v13_retry_staged_source_tests_v1'"
assert s.count(needle)==1
addition='''# Declared audit-map consistency: no new read, selection or runtime authority.
oldraw=(O/'build.draft02.py').read_bytes();assert hashlib.sha256(oldraw).hexdigest()=='d7443e0ce3189d297b2e8f496cbd61333860052f5c9d1672c2f8ba80a5c96a16'
oldn={'__name__':'_preserved_gap_fixture'};exec(compile(oldraw,str(O/'build.draft02.py'),'exec'),oldn)
for later in ('binder_root','binder_peer'):
 for side in ('root','peer'):
  claim={p:hashlib.sha256(b).hexdigest()for p,b in df.items()};claim[cp[later]['path']]='0'*64
  r,p,m=authority('driver',{p:hashlib.sha256(b).hexdigest()for p,b in df.items()},root_extra={'checked_files':claim}if side=='root'else None,peer_extra={'checked_files':claim}if side=='peer'else None)
  changed=copy.deepcopy(cp);changed['binder_parameters']['driver_root']=r;changed['binder_parameters']['driver_peer']=p
  oldfiles,_=oldn['build_capture_builder'](changed,m)
  check('preserved02 demonstrates declared-map gap '+side+' -> '+later,oldfiles==cf)
  rejects('rehashed cross-stage declared conflict '+side+' -> '+later,lambda changed=changed,m=m:n['build_capture_builder'](changed,m),'read conflicts with declared clearance pin')
claim={p:hashlib.sha256(b).hexdigest()for p,b in df.items()};claim[cp['binder_root']['path']]=cp['binder_root']['sha256'];claim[cp['binder_peer']['path']]=cp['binder_peer']['sha256']
r,p,m=authority('driver',{p:hashlib.sha256(b).hexdigest()for p,b in df.items()},root_extra={'checked_files':claim});changed=copy.deepcopy(cp);changed['binder_parameters']['driver_root']=r;changed['binder_parameters']['driver_peer']=p
consistent,consistentreport=n['build_capture_builder'](changed,m)
check('consistent later declared pins preserve exact generated source',consistent==cf)
ledger=n['Metadata']({});unread=n['C']+'/fictional-unread-metadata.json';ledger.claim(unread,'1'*64)
check('declared ledger performs no read and adds no checked metadata',ledger.checked=={}and ledger.declared=={unread:'1'*64})
ledger.claim(unread,'1'*64);rejects('conflicting declarations without physical read',lambda:ledger.claim(unread,'2'*64),'conflicting declared clearance pins')
ledger=n['Metadata'](metadata);ledger.raw(dp['planner_peer']);rejects('declared map conflicts with previously authenticated metadata',lambda:ledger.claim(dp['planner_peer']['path'],'0'*64),'declaration conflicts with authenticated metadata')
ledger=n['Metadata'](metadata);ledger.claim(dp['planner_peer']['path'],'0'*64);rejects('later authenticated read conflicts with prior declaration',lambda:ledger.raw(dp['planner_peer']),'read conflicts with declared clearance pin')
'''
s=s.replace(needle,addition+needle);ast.parse(s)
with(O/'test_staged03.py').open('x')as f:f.write(s)
print({'test_sha256':hashlib.sha256(s.encode()).hexdigest(),'source_only':True})
