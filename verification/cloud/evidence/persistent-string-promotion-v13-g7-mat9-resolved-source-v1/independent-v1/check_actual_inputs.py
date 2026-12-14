"""Validate actual review inputs through frozen pure helpers, without MAT output."""
import ast,copy,datetime,hashlib,json,math,re,sys
from pathlib import Path
I=Path(__file__).parent;Q=I.parent;E=Q.parent;C=E.parent
B=E/'persistent-string-promotion-v13-g7-mat9-retarget-source-v1'
A=E/'persistent-string-promotion-v14-combined-source-root-v1'
pins={};checks=[]
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p,h,size=None):
    with Path(p).open('rb')as f:b=f.read(16*2**20+1)
    assert len(b)<=16*2**20 and sha(b)==h and(size is None or len(b)==size),str(p)
    pins[str(p)]=h;return b
def yes(label,v):
    assert v,label
    checks.append(label)
source=read(B/'build.draft03.py','d8271cb63e1a20f29b04b53b0558b36f2f939c35affd4b7932e860c0aa529585',20816)
staged_review=json.loads(read(B/'independent-v1/review.json','80fbf9fbc4cd1d35f870b74df602f6b7e6d08bfae23fd2fc5c4065cb2799aae7'))
root_path=C/'persistent-string-promotion-recovery-root-source-review-v14.json'
peer_path=C/'persistent-string-promotion-recovery-independent-source-review-v14.json'
root_bytes=read(root_path,'016f45ba49d0d52f9a37f38be1aec2abfd306eefe80a3af11d7546b9be7a1540',133101)
peer_bytes=read(peer_path,'84dd7a0aa52e34116c5b3ada20ca52965c02149d2119d04c96521a8dd1086010',138114)
generation_bytes=read(A/'generation.json','a88af8205d026fecd69ca5acd4a5d1afbe5cc6e844c29070bdd180628f6af2a8',14115)
receipt_bytes=read(A/'issuance-tool-return.json','ddb1848555ecee2449e212e1c5002cd0f523cc66dec9fe7d00e704dd77ff4a3d')
generation=json.loads(generation_bytes);receipt=json.loads(receipt_bytes)
yes('actual source issuance schema and source-only scope',generation['schema']=='promotion_v14_combined_source_root_issuance_v1'and generation['source_review_passed']is True and generation['blocking_findings']==[]and all(generation[k]is False for k in['MAT9_placed','current_SC_capture_or_absence_claim','final_U_K_R_fit_established','operational_source_imported_or_executed','runtime_admission','proof_acceptance','full_port_complete']))
yes('actual root and peer descriptors agree with issuance record',generation['canonical_root']=={'path':str(root_path),'sha256':sha(root_bytes),'bytes':len(root_bytes)}and generation['canonical_peer']=={'path':str(peer_path),'sha256':sha(peer_bytes),'bytes':len(peer_bytes)})
yes('actual995d40 receipt names issuance source and successful terminal',receipt['tool']=='exec_command'and receipt['arguments']['cmd']=='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12 verification/cloud/evidence/persistent-string-promotion-v14-combined-source-root-v1/issue.py'and receipt['arguments']['workdir']==str(C.parent.parent)and receipt['result']['chunk_id']=='995d40'and receipt['result']['exit_code']==0 and'session_id'not in receipt['result'])
terminal=json.loads(receipt['result']['output'])
yes('actual receipt stdout joins generation and canonical bytes',terminal['generation']=={'path':str(A/'generation.json'),'sha256':sha(generation_bytes),'bytes':len(generation_bytes)}and terminal['canonical_root']==generation['canonical_root']and terminal['canonical_peer']==generation['canonical_peer'])
yes('issuance52 metadata descriptor counts and totals internally agree',len(generation['checked_source_metadata'])==generation['source_metadata_file_count']==terminal['metadata_files']==52 and sum(v['bytes']for v in generation['checked_source_metadata'].values())==generation['source_metadata_bytes']==terminal['metadata_bytes']==3057420)
ns={'__name__':'independent_actual_input_frozen_pure_helpers'}
exec(compile(source,str(B/'build.draft03.py'),'exec'),ns)
raw_fixed={name:read(ref['path'],ref['sha256'])for name,ref in ns['FIXED'].items()}
held_ref=generation['held_peer'];held_bytes=read(held_ref['path'],held_ref['sha256'])
yes('actual canonical peer is exact reviewed held copy',held_bytes==peer_bytes)
yes('frozen staged review binds selected builder and remains unchanged',staged_review['selected_builder']=={'path':str(B/'build.draft03.py'),'sha256':sha(source),'bytes':len(source)}and staged_review['source_review_passed']is True and staged_review['actual_MAT9_derivation_verified']is False)
for name,ref in ns['FIXED'].items():
    yes('issuance metadata descriptor includes unchanged fixed input '+name,generation['checked_source_metadata'].get(ref['path'])=={'sha256':ref['sha256'],'bytes':len(raw_fixed[name])})
active=False;events=[]
def audit(event,args):
    if active and(event=='open'or event.startswith(('os.','subprocess.','socket.','ctypes.'))):
        events.append(event);raise AssertionError('pure helper side effect')
sys.addaudithook(audit);active=True
params=ns['pending_parameters']();params['source_root']={'path':str(root_path),'sha256':sha(root_bytes)};params['source_peer']={'path':str(peer_path),'sha256':sha(peer_bytes)}
buffers={ns['FIXED'][k]['path']:v for k,v in raw_fixed.items()};buffers[str(root_path)]=root_bytes;buffers[str(peer_path)]=peer_bytes
validated=ns['parameters'](params);raw=ns['_metadata'](buffers,validated);ns['_known'](raw)
yes('frozen staged parameters and exact ten real input buffers validate',len(raw)==10 and validated==params)
sources=ast.literal_eval(ns['assignment'](ast.parse(raw['materializer']),'SOURCES').value)
for name in ns['ROLES']:
    ref=params[name]if name in['source_root','source_peer']else ns['FIXED'][name]
    sources[name]=(ref['path'],ref['sha256'])
expected_root,expected_peer=ns['_maps'](raw,validated,sources)
root,peer=ns['_clearances'](raw,validated,expected_root,expected_peer)
yes('actual canonical root10 peer12 schemas and full descriptor joins pass',len(root)==10 and len(peer)==12 and root['independent_source_review']==params['source_peer'])
yes('actual root901 equals current peer900 plus actual peer digest',root['checked_files']==peer['checked_files']|{str(peer_path):sha(peer_bytes)}and len(root['checked_files'])==901 and len(peer['checked_files'])==900)
yes('actual timestamps are zeroUTC and placement then peer then root',all(datetime.datetime.fromisoformat(d['recorded_utc']).utcoffset()==datetime.timedelta(0)for d in[root,peer])and root['recorded_utc']==generation['recorded_utc'])
yes('actual peer16 provenance and19 scope match frozen validator',len(peer['offline_source_review_provenance'])==16 and peer['scope']==ns['PEER_SCOPE']and len(peer['scope'])==19)
yes('all five new repair leaves remain outside actual combined maps',all(ns['PROVENANCE'][k]['path']not in root['checked_files']for k in['repair_source_candidate','repair_source_manifest','repair_source_freeze','repair_independent_review','repair_root_review']))
yes('MAT9 target and root self paths remain absent from source maps',ns['TARGET']not in root['checked_files']and str(root_path)not in root['checked_files'])
yes('pure helper validation caused no forbidden side effects',events==[])
active=False
with Path(__file__).open('rb')as f:b=f.read(16*2**20+1)
assert len(b)<=16*2**20;pins[str(Path(__file__))]=sha(b)
report={'schema':'promotion_v13_g7_mat9_actual_input_validation_independent_v1','actual_input_validation_passed':True,'blocking_findings':[],
'selected_builder':{'path':str(B/'build.draft03.py'),'sha256':sha(source)},'actual_root':generation['canonical_root'],'actual_peer':generation['canonical_peer'],
'actual_issuance_generation':{'path':str(A/'generation.json'),'sha256':sha(generation_bytes),'bytes':len(generation_bytes)},'actual_issuance_receipt':{'path':str(A/'issuance-tool-return.json'),'sha256':sha(receipt_bytes),'chunk_id':'995d40','exit_code':0},
'checks':checks,'check_count':len(checks),'checked_files':{},'offline_audit_checked_files':dict(sorted(pins.items())),
'exact_input_buffer_count':10,'exact_input_buffer_bytes':sum(map(len,buffers.values())),
'scope':'Only frozen pure parameter/metadata/known/maps/clearances helpers validated actual canonical review metadata. No _retarget or build call generated MAT source. No52-map or900-source closure rescan; broader issuance audit belongs to the boundary reviewer.',
'actual_MAT9_derivation_verified':False,'candidate_source_generated':False,'resolved_parameters_written':False,'inventory_bytes_replayed':False,'operational_code_executed':False,'actual_target_writes':False,'new_root_authority_issued':False,'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
raw_report=encode(report)if 'encode'in globals()else(json.dumps(report,sort_keys=True,indent=2)+'\n').encode()
with(I/'actual-input-review.json').open('xb')as f:f.write(raw_report)
print(json.dumps({'report_sha256':sha(raw_report),'checks':len(checks),'metadata_pins':len(pins),'actual_input_validation_passed':True,'candidate_source_generated':False,'full_port_complete':False},sort_keys=True))
