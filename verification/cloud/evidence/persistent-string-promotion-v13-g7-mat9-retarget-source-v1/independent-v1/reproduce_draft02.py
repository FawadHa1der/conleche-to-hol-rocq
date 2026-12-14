"""Source-only reproductions; fictional root documents stay in memory only."""
import ast,copy,datetime,hashlib,json,math,re,sys
from pathlib import Path
I=Path(__file__).parent;Q=I.parent;E=Q.parent
pins={}
def read(p,h):
    with Path(p).open('rb')as f:b=f.read(16*2**20+1)
    assert len(b)<=16*2**20 and hashlib.sha256(b).hexdigest()==h
    pins[str(p)]=h;return b
def encode(v):return(json.dumps(v,sort_keys=True,indent=2)+'\n').encode()
def sha(b):return hashlib.sha256(b).hexdigest()
source=read(Q/'build.draft02.py','3d9d14d4a307d6d83dcafb189e141a4f048a14ba7dd6b50a0a237278fdc17e3f')
ns={'__name__':'independent_pure_draft02_reproduction'}
exec(compile(source,str(Q/'build.draft02.py'),'exec'),ns)
raw={k:read(v['path'],v['sha256'])for k,v in ns['FIXED'].items()}
peer_path=E/'persistent-string-promotion-v14-combined-peer-held-v1/combined-peer.held.json'
held_peer=read(peer_path,'84dd7a0aa52e34116c5b3ada20ca52965c02149d2119d04c96521a8dd1086010')
active=False;events=[]
def audit(event,args):
    if active and(event=='open'or event.startswith(('os.','subprocess.','socket.','ctypes.'))):
        events.append(event);raise AssertionError('side effect')
sys.addaudithook(audit);active=True
try:ns['_known'](raw)
except ValueError as exc:known_error=str(exc)
else:raise AssertionError('draft02 unexpectedly accepted pinned concrete shape')
assert known_error=='record widens source/runtime/proof authority'
concrete=json.loads(raw['concrete_peer'])
assert 'canonical_source_or_provider_or_runtime_executed'not in concrete
params=ns['pending_parameters']();params['source_peer']={'path':ns['PEER_PATH'],'sha256':sha(held_peer)}
peer=json.loads(held_peer);peer_time=datetime.datetime.fromisoformat(peer['recorded_utc'])
root_map=dict(peer['checked_files']);root_map[ns['PEER_PATH']]=sha(held_peer)
root={'schema':'persistent_string_promotion_recovery_root_source_review_v13','issuer':'root','recorded_utc':(peer_time+datetime.timedelta(minutes=1)).isoformat(),'source_review_passed':True,'blocking_findings':[],'checked_files':root_map,'independent_source_review':dict(params['source_peer']),'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
fixture=dict(raw);fixture['source_peer']=held_peer;fixture['source_root']=encode(root);params['source_root']={'path':ns['ROOT_PATH'],'sha256':sha(fixture['source_root'])}
ns['_clearances'](fixture,params,root_map,peer['checked_files'])
shifted_peer=copy.deepcopy(peer);offset=datetime.timezone(datetime.timedelta(hours=1))
shifted_peer['recorded_utc']=peer_time.astimezone(offset).isoformat()
peer_bytes=encode(shifted_peer);shifted_params=copy.deepcopy(params);shifted_params['source_peer']['sha256']=sha(peer_bytes)
shifted_root=copy.deepcopy(root);shifted_root['recorded_utc']=(peer_time+datetime.timedelta(minutes=1)).astimezone(offset).isoformat()
shifted_root['independent_source_review']=dict(shifted_params['source_peer']);shifted_root['checked_files'][ns['PEER_PATH']]=sha(peer_bytes)
root_bytes=encode(shifted_root);shifted_params['source_root']['sha256']=sha(root_bytes)
shifted=dict(raw);shifted['source_peer']=peer_bytes;shifted['source_root']=root_bytes
ns['_clearances'](shifted,shifted_params,shifted_root['checked_files'],shifted_peer['checked_files'])
assert datetime.datetime.fromisoformat(shifted_root['recorded_utc']).utcoffset()!=datetime.timedelta(0)
assert events==[]
active=False
with Path(__file__).open('rb')as f:b=f.read(16*2**20+1)
assert len(b)<=16*2**20;pins[str(Path(__file__))]=sha(b)
report={'schema':'promotion_v13_g7_mat9_draft02_independent_findings_v1','selected_source':{'path':str(Q/'build.draft02.py'),'sha256':sha(source)},'findings':[{'id':'concrete_review_absent_field','reproduced':True,'behavior':'_known rejects pinned actual9ced concrete review because it demands absent canonical_source_or_provider_or_runtime_executed flag.','actual_error':known_error,'required_correction':'Use actual scoped false fields and authenticated execution_scope; do not invent a field in old review.'},{'id':'non_UTC_clearance_timestamp','reproduced':True,'behavior':'_clearances accepts in-memory rehashed root/peer timestamps at+01:00; actual MAT utc and guard chronology require zero offset.','required_correction':'Require utcoffset()==datetime.timedelta(0) while preserving placement<=peer<=root chronology.'}],'fictional_fixture_scope':'A positive UTC control and nonUTC mutation used a fictional root entirely in memory. Neither root bytes nor altered peer bytes nor resolved parameters were written. No future actual authority is claimed.','checked_files':{},'offline_audit_checked_files':dict(sorted(pins.items())),'future_actual_root_or_peer_resolved':False,'actual_target_writes':False,'operational_code_executed':False,'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
b=encode(report)
with(I/'draft02-findings.json').open('xb')as f:f.write(b)
print(json.dumps({'findings_sha256':sha(b),'reproduced_findings':2,'metadata_pins':len(pins),'fictional_root_written':False,'full_port_complete':False},sort_keys=True))
