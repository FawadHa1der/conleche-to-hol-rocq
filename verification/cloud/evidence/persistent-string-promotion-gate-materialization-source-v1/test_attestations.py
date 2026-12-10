"""Fictional attestations/caps and real pure V4 refusals; no actual input reads."""
import contextlib,copy,io,json,runpy
from pathlib import Path
H=Path(__file__).resolve().parent
with contextlib.redirect_stdout(io.StringIO()):base=runpy.run_path(str(H/'test_protocol.py'))
ns=base['ns'];d=base['d'];checks=[]
def check(name,accept,fn):
 try:fn()
 except (ValueError,KeyError,TypeError,AttributeError)as error:
  if accept:raise
  checks.append({'name':name,'accepted':False,'error':str(error)})
 else:
  assert accept,name+' unexpectedly passed';checks.append({'name':name,'accepted':True})
def fixture():
 request=copy.deepcopy(base['request']);capsule=base['fixture']()[0];prepared=copy.deepcopy(base['original'])
 prep={k:False for k in ns['PREPARATION_ACCEPTANCE_FIELDS'].split()}
 prep.update(schema='persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2',issuer='root',recorded_utc='2026-01-01T00:00:00+00:00',preparation_result=capsule['original_preparation'],history=prepared['history_ref'],tool_terminal_collection=capsule['preparation_collection'],actual_tool_session=1234,actual_tool_terminal_exit_code=0,actual_tool_terminal_collected=True,actual_full_preparation_accepted=True,exact_reviewed_dispatch_and_full_collection_verified=True,both_complete_input_pass_journals_verified=True,input_count=3,input_bytes_per_pass=20,complete_input_count_with_history=4)
 prep['checked_files']={v['path']:v['sha256']for v in (prep['preparation_result'],prep['history'],prep['tool_terminal_collection'])}
 boundary={k:False for k in ns['BOUNDARY_ACCEPTANCE_FIELDS'].split()};boundary.update(schema='persistent_string_promotion_final_boundary_root_terminal_acceptance_v1',issuer='root',recorded_utc='2026-01-01T00:00:00+00:00',capsule=request['capsule'],independent_boundary_review=request['independent_boundary_review'],tool_terminal_collection=d(ns['BOUNDARY_COLLECTION']),actual_tool_terminal_reviewed=True,actual_boundary_terminal_accepted=True)
 return request,capsule,prepared,prep,boundary
check('closed24/10 root attestations bind exact result history collections capsule report',True,lambda:ns['validate_attestations'](*fixture()))
def synchronous():a=fixture();a[3]['actual_tool_session']=None;ns['validate_attestations'](*a)
check('synchronous terminal collection permits null session with root linkage',True,synchronous)
for field in ('actual_tool_terminal_collected','actual_full_preparation_accepted','exact_reviewed_dispatch_and_full_collection_verified','both_complete_input_pass_journals_verified'):
 def run(field=field):a=fixture();a[3][field]=False;ns['validate_attestations'](*a)
 check('preparation missing root attestation '+field,False,run)
for field in ('independent_actual_boundary_review_accepted','independent_physical_reread_performed_by_root_metadata_helper','current_process_absence_observed','ordinary_proof_or_audit_command_job_created','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'):
 def run(field=field):a=fixture();a[3][field]=True;ns['validate_attestations'](*a)
 check('preparation incorrect authority '+field,False,run)
for field in ('preparation_result','history','tool_terminal_collection'):
 def run(field=field):a=fixture();a[3][field]=d(ns['ROOT']/'fictional/wrong');ns['validate_attestations'](*a)
 check('preparation broken link '+field,False,run)
for value in (False,1,-1,'0'):
 def run(value=value):a=fixture();a[3]['actual_tool_terminal_exit_code']=value;ns['validate_attestations'](*a)
 check('preparation strict zero exit '+repr(value),False,run)
for value in (True,0,-1,'1234'):
 def run(value=value):a=fixture();a[3]['actual_tool_session']=value;ns['validate_attestations'](*a)
 check('preparation positive primitive session '+repr(value),False,run)
for field in ('capsule','independent_boundary_review','tool_terminal_collection'):
 def run(field=field):a=fixture();a[4][field]=d(ns['ROOT']/'fictional/wrong');ns['validate_attestations'](*a)
 check('boundary broken link '+field,False,run)
for field in ('actual_tool_terminal_reviewed','actual_boundary_terminal_accepted'):
 def run(field=field):a=fixture();a[4][field]=False;ns['validate_attestations'](*a)
 check('boundary missing attestation '+field,False,run)
for index in (3,4):
 def run(index=index):a=fixture();a[index]['unexpected']=False;ns['validate_attestations'](*a)
 check('root attestation closed fields '+str(index),False,run)
saved=ns['inspect_leaf'];calls=[]
def inspect(p,digest):calls.append(str(p));return {'identity':{'size':256*2**20}}
ns['inspect_leaf']=inspect
try:
 p={str(ns['ROOT']/f'fictional/leaf{i}'):'a'*64 for i in range(8)}
 check('exact2GiB inventory accepted without reading content',True,lambda:ns['preflight'](p))
 check('over2GiB inventory refused before any read',False,lambda:ns['preflight']({**p,str(ns['ROOT']/'fictional/extra'):'a'*64}))
 calls.clear();p={str(ns['ROOT']/f'fictional/leaf{i}'):'a'*64 for i in range(8193)}
 check('over8192 declared leaves refused before inspection',False,lambda:ns['preflight'](p));assert calls==[]
finally:ns['inspect_leaf']=saved
path=base['E']/'persistent-string-promotion-boundary-builder-source-v4/materialize_boundary.py';raw=path.read_bytes();ns['MATERIALIZER']=path;ns['MATERIALIZER_SHA']='b8613cf43381e69ba0f5823055a0fdcdca0e9d2831ac9e7a1fd205c6c032bcd5'
module=ns['load_materializer'](raw)
check('exact frozen full V4 prepare refuses empty bindings',False,lambda:module['prepare']({},{}))
check('exact frozen full V4 materialize refuses empty issuance',False,lambda:module['materialize']({},{},{}))
result={'schema':'persistent_string_promotion_gate_writer_attestation_fictional_checks_v1','checks':checks,'check_count':len(checks),'inherited_protocol_checks_reproduced':len(base['checks']),'all_passed':True,'scope':'fictional root documents, mocked size inventory, exact real V4 negative calls only; no positive production acceptance','actual_capture_scan_or_gate_invoked':False,'proof_acceptance':False,'full_port_complete':False}
print(json.dumps(result,sort_keys=True,indent=2))
