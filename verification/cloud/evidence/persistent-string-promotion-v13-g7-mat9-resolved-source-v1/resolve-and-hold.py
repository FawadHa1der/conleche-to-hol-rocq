"""Bounded independent held derivation. Does not read or write the MAT9 target."""
import ast
import builtins
import hashlib
import json
import os
from pathlib import Path
import subprocess
from unittest.mock import patch

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
E = C / 'evidence'
S = E / 'persistent-string-promotion-v13-g7-mat9-retarget-source-v1'
O = E / 'persistent-string-promotion-v13-g7-mat9-resolved-source-v1'
I = E / 'persistent-string-promotion-v14-combined-source-root-v1'
BUILDER = {'path': str(S/'build.draft03.py'), 'sha256': 'd8271cb63e1a20f29b04b53b0558b36f2f939c35affd4b7932e860c0aa529585'}
ROOT = {'path': str(C/'persistent-string-promotion-recovery-root-source-review-v14.json'), 'sha256': '016f45ba49d0d52f9a37f38be1aec2abfd306eefe80a3af11d7546b9be7a1540'}
PEER = {'path': str(C/'persistent-string-promotion-recovery-independent-source-review-v14.json'), 'sha256': '84dd7a0aa52e34116c5b3ada20ca52965c02149d2119d04c96521a8dd1086010'}
GEN = {'path': str(I/'generation.json'), 'sha256': 'a88af8205d026fecd69ca5acd4a5d1afbe5cc6e844c29070bdd180628f6af2a8'}
RECEIPT = {'path': str(I/'issuance-tool-return.json'), 'sha256': 'ddb1848555ecee2449e212e1c5002cd0f523cc66dec9fe7d00e704dd77ff4a3d'}
reads = {}
checks = []
def check(ok, name):
    if not ok: raise AssertionError(name)
    checks.append(name)
def sha(raw): return hashlib.sha256(raw).hexdigest()
def read(ref):
    with open(ref['path'], 'rb') as f: raw = f.read(16*2**20+1)
    check(len(raw) <= 16*2**20 and sha(raw) == ref['sha256'], 'authenticated '+ref['path'])
    reads[ref['path']] = {'sha256':sha(raw), 'bytes':len(raw)}
    return raw
def encode(value): return (json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def write(name, raw):
    p = O/name
    with p.open('xb') as f: f.write(raw)
    return {'path':str(p),'sha256':sha(raw),'bytes':len(raw)}
source = read(BUILDER)
module = {'__name__':'pure_mat9_retarget'}
exec(compile(source,BUILDER['path'],'exec'),module)
strict = module['strict']
gen_raw = read(GEN); receipt_raw = read(RECEIPT)
gen = strict(gen_raw); receipt = strict(receipt_raw)
check(gen['schema']=='promotion_v14_combined_source_root_issuance_v1' and gen['source_review_passed'] is True and gen['blocking_findings']==[], 'actual source issuance passed')
for field in ('MAT9_placed','current_SC_capture_or_absence_claim','final_U_K_R_fit_established','offline_provenance_in_runtime_map','operational_source_imported_or_executed','proof_acceptance','runtime_admission','source900_scan_repeated','full_port_complete'):
    check(gen[field] is False,'issuance false '+field)
check(gen['old15721_selection_must_remain'] is True and gen['old892_inputs_retained'] is True,'old obligations retained')
check(set(receipt)=={'tool','arguments','result'} and receipt['tool']=='exec_command','actual tool envelope')
check(receipt['arguments']=={'cmd':'/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12 verification/cloud/evidence/persistent-string-promotion-v14-combined-source-root-v1/issue.py','max_output_tokens':3000,'workdir':'/workspace/conleche-to-hol-rocq'},'actual issuance command')
r = receipt['result']
check(set(r)=={'chunk_id','exit_code','original_token_count','output','wall_time_seconds'} and r['chunk_id']=='995d40' and type(r['exit_code']) is int and r['exit_code']==0,'actual synchronous terminal')
stdout = strict(r['output'].encode())
check(set(stdout)=={'canonical_peer','canonical_root','full_port_complete','generation','metadata_bytes','metadata_files','proof_acceptance','runtime_admission'},'actual stdout domain')
check(stdout['generation']==dict(GEN,bytes=len(gen_raw)),'actual generation receipt join')
for key in ('proof_acceptance','runtime_admission','full_port_complete'): check(stdout[key] is False,'stdout false '+key)
check(stdout['metadata_bytes']==gen['source_metadata_bytes']==3057420 and stdout['metadata_files']==gen['source_metadata_file_count']==52,'bounded prior audit counts only')
params = module['pending_parameters']()
params.update(source_root=ROOT,source_peer=PEER)
buffers = {ref['path']:read(ref) for ref in module['FIXED'].values()}
buffers.update({ROOT['path']:read(ROOT),PEER['path']:read(PEER)})
check(len(buffers)==10 and sum(map(len,buffers.values()))==1330052,'exact ten bounded API buffers')
for key,ref in (('canonical_root',ROOT),('canonical_peer',PEER)):
    check(gen[key]==stdout[key]==dict(ref,bytes=len(buffers[ref['path']])),'actual canonical join '+key)
for ref in module['FIXED'].values():
    check(gen['checked_source_metadata'][ref['path']]==reads[ref['path']],'known metadata issuance join '+ref['path'])
def forbidden(*a,**k): raise AssertionError('I/O forbidden during pure API')
patches=[]
for owner,names in ((builtins,('open','input')),(os,('open','stat','lstat','listdir','scandir','system','fork','posix_spawn')),(subprocess,('Popen','run','call','check_call','check_output')),(Path,('open','read_bytes','read_text','write_bytes','write_text','stat','lstat','exists','is_file','is_dir','iterdir','glob','rglob','mkdir','unlink','rename','replace'))):
    for name in names:
        if hasattr(owner,name): patches.append(patch.object(owner,name,forbidden))
for p in patches: p.start()
try: result=module['build'](buffers,params)
finally:
    for p in reversed(patches): p.stop()
check(set(result)=={'files','report'} and set(result['files'])=={module['TARGET']},'single pure proposed target')
candidate=result['files'][module['TARGET']]
check(type(candidate) is bytes and len(candidate)==62250,'held source exact length')
old=buffers[module['FIXED']['materializer']['path']]
def sources(raw):
    return ast.literal_eval(next(n.value for n in ast.parse(raw).body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='SOURCES'))
before,after=sources(old),sources(candidate)
check(set(before)==set(after) and len(before)==27,'27 roles conserved')
check({k for k in before if before[k]!=after[k]}==set(module['ROLES']),'exact six changed roles')
reversed_candidate=candidate
for role in module['ROLES']:
    for a,b in zip(before[role],after[role]):
        check(reversed_candidate.count(b.encode())==1,'unique new literal '+role)
        reversed_candidate=reversed_candidate.replace(b.encode(),a.encode(),1)
check(reversed_candidate==old,'inverse twelve spans gives every baseline byte')
check(result['report']['candidate']=={'path':module['TARGET'],'sha256':sha(candidate),'bytes':62250},'pure report candidate joins')
for name in ('actual_MAT9_placement','MAT9_source_root_review','MAT9_source_peer_review'):
    check(result['report'][name] is None,'pure report remains non-placement '+name)
O.mkdir(parents=True,exist_ok=True)
outputs={}
outputs['parameters']=write('parameters.resolved.json',encode(params))
outputs['metadata_inputs']=write('metadata-inputs.json',encode({p:{'sha256':sha(b),'bytes':len(b)} for p,b in buffers.items()}))
outputs['pure_report']=write('pure-derivation.json',encode(result['report']))
outputs['held_source']=write('materialize_boundary.held.py',candidate)
resolution={
 'schema':'promotion_v13_g7_mat9_actual_resolved_held_source_v1',
 'source_only':True,'source_derivation_passed':True,'blocking_findings':[],
 'builder':BUILDER,'issuance':GEN,'issuance_tool_return':RECEIPT,
 'issuance_terminal_chunk':'995d40','source_root':ROOT,'source_peer':PEER,
 'proposed_target':module['TARGET'],'outputs':outputs,'check_count':len(checks),
 'checks':checks,'bounded_read_metadata':reads,
 'all_other_source_bytes_unchanged':True,'changed_roles':list(module['ROLES']),
 'actual_MAT9_target_read_or_written':False,'actual_MAT9_placement':None,
 'MAT9_source_root_review':None,'MAT9_source_peer_review':None,
 'source900_or_issuance52_scan_repeated':False,'materializer_or_provider_executed':False,
 'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
resolution_ref=write('resolution.json',encode(resolution))
print(json.dumps({'resolution':resolution_ref,'outputs':outputs,'proposed_candidate':result['report']['candidate'],'checks':len(checks),'full_port_complete':False},sort_keys=True))
