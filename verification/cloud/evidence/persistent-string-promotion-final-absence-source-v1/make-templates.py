"""Source-only inert templates; no activation or scan."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-final-absence-source-v1'
def put(p,raw):
    with p.open('xb')as f:f.write(raw)
    return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()}
def save(p,v):return put(p,(json.dumps(v,sort_keys=True,indent=2)+'\n').encode())
source=H/'collector.py';digest=hashlib.sha256(source.read_bytes()).hexdigest()
loader=(E/'hol-remaining100-success-portable-outer-source-v2/exact-source-dispatch-guard.py.txt').read_bytes()
put(H/'exact-source-dispatch-guard.py.txt',loader)
activation=save(H/'root-disposition-template.json',{'schema':'persistent_string_promotion_final_absence_root_disposition_v1','issuer':'root','issued_utc':None,'source':{'path':str(source),'sha256':digest},'root_source_review':{'path':str(C/'persistent-string-promotion-final-absence-root-source-review-v1.json'),'sha256':None},'prepared_result':{'path':str(E/'persistent-string-promotion-boundary-bindings-v8/preparation-result.json'),'sha256':None},'actual_preparation_accepted':False,'no_intervening_command_jobs':False,'proof_acceptance':False,'full_port_complete':False})
command=save(H/'command-template.json',{'schema':'persistent_string_promotion_final_absence_command_template_v1','cwd':str(R),'argv':['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','-I','-B','-c',loader.decode(),str(source),digest,digest,None],'only_null_argument':'root-issued exact activation SHA256','root_disposition_path':str(C/'persistent-string-promotion-final-absence-root-disposition-v1.json'),'actual_prepared_result':None,'actual_root_source_review':None,'actual_root_activation':None,'actual_command_request':None,'actual_terminal_collection':None,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'source':{'path':str(source),'sha256':digest},'root_disposition_template':activation,'command_template':command,'actual_process_scan':False,'proof_acceptance':False,'full_port_complete':False}))
