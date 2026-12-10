"""Finite source-only packet assembly. Never follows actual runtime descriptors."""
import datetime,hashlib,json
from pathlib import Path
ROOT=Path('/workspace/conleche-to-hol-rocq');C=ROOT/'verification/cloud';E=C/'evidence';H=Path(__file__).parent
def sha(b):return hashlib.sha256(b).hexdigest()
def encode(v):return (json.dumps(v,sort_keys=True,indent=2)+'\n').encode()
def put(p,v):
    raw=encode(v)
    with p.open('xb')as f:f.write(raw)
    return {'path':str(p),'sha256':sha(raw)}
def source(p,h=None):
    assert p.stat().st_size<=64*2**20;raw=p.read_bytes();assert h is None or sha(raw)==h
    return {'path':str(p),'sha256':sha(raw),'bytes':len(raw)}
scope={'__name__':'_source_seal'};exec(compile((H/'review.py').read_bytes(),str(H/'review.py'),'exec'),scope)
writer=scope['module'](source(scope['WRITER'][0],scope['WRITER'][1])and scope['WRITER'][0].read_bytes(),scope['WRITER'][0])
externals=[scope[k]for k in ('WRITER','WRITER_REVIEW','POST','COMMAND','GUARD_COMMAND','TERMINAL')]+[(writer['MATERIALIZER'],writer['MATERIALIZER_SHA']),(writer['MATERIALIZER_REVIEW'],writer['MATERIALIZER_REVIEW_SHA'])]
pins={str(p):source(p,h)['sha256']for p,h in externals}
cmd=json.loads(scope['COMMAND'][0].read_bytes());selfref=source(H/'review.py')
argv=[*cmd['argv'][:5],str(H/'review.py'),selfref['sha256'],selfref['sha256'],None,None]
put(H/'command-template.json',{'schema':'persistent_string_promotion_gate_materialization_root_post_command_template_v1','argv':argv,'cwd':str(ROOT),'late_arguments':['exact complete writer tool-terminal collection SHA256','exact writer root request SHA256'],'root_explicit_invocation_required':True,'actual_command_request':None,'actual_collection':None,'actual_acceptance':None,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False})
put(H/'root-acceptance-contract.json',{'schema':'persistent_string_promotion_gate_materialization_root_post_acceptance_contract_v1','acceptance_path':str(scope['ACCEPTANCE']),'acceptance_schema':'persistent_string_promotion_gate_materialization_root_actual_acceptance_v1','guard_request_path':str(scope['OUT']/'guard-command-request.json'),'guard_request_fields':['cmd','workdir','yield_time_ms','max_output_tokens'],'guard_request_yield_time_ms':1000,'guard_request_max_output_tokens':6000,'exclusive_outputs':True,'transactional_pair':False,'successful_actual_helper_terminal_required':True,'actual_writer_collection_path':str(scope['COLLECTION']),'actual_writer_collection_fields':11,'writer_outcome_fields':25,'writer_output_descriptors':10,'gate_fields':26,'materialization_result_fields':14,'checked_boundary_fields':11,'issuance_fields':9,'full_unchanged_post_validator':{'path':str(scope['POST'][0]),'sha256':scope['POST'][1]},'schema_only_adapter':True,'independent_physical_payload_reread':False,'current_absence_observed':False,'guard_executed':False,'proof_acceptance':False,'full_port_complete':False})
names=['review.py','test_fictional.py','CONTRACT.md','seal_source.py','test-tool-collection.json','fictional-attempt01.stdout.json','fictional-attempt01.stderr.txt','command-template.json','root-acceptance-contract.json']
entries=[source(H/name)for name in names];timestamp=datetime.datetime.now(datetime.timezone.utc).isoformat()
manifest=put(H/'manifest.json',{'schema':'persistent_string_promotion_gate_root_post_source_manifest_v1','recorded_utc':timestamp,'source_only':True,'files':entries,'external_source_controls':pins,'proof_acceptance':False,'full_port_complete':False})
freeze=put(H/'freeze.json',{'schema':'persistent_string_promotion_gate_root_post_source_freeze_v1','recorded_utc':timestamp,'manifest':manifest,'source':{'path':selfref['path'],'sha256':selfref['sha256']},'file_count':len(entries),'external_source_control_count':len(pins),'source_only':True,'actual_execution_authorized':False,'proof_acceptance':False,'full_port_complete':False})
checked={**pins,**{x['path']:x['sha256']for x in entries},manifest['path']:manifest['sha256'],freeze['path']:freeze['sha256']}
candidate=put(C/'persistent-string-promotion-gate-materialization-root-post-source-candidate-v1.json',{'schema':'persistent_string_promotion_gate_root_post_source_candidate_v1','recorded_utc':timestamp,'source':{'path':selfref['path'],'sha256':selfref['sha256']},'manifest':manifest,'freeze':freeze,'checked_files':checked,'fictional_check_count':44,'all_fictional_checks_passed':True,'source_review_pending':True,'actual_collection':None,'actual_acceptance':None,'actual_guard_request':None,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'candidate':candidate,'manifest':manifest,'freeze':freeze,'source':selfref,'checked_file_count':len(checked),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
