"""Finite root metadata review; no archive decoding or operational job."""
import ast, base64, datetime, hashlib, json, math, os, re, shlex, stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq'); C=R/'verification/cloud'; E=C/'evidence'
HERE=E/'hol-remaining100-success-preservation-root-launch-v1'
OUT=E/'hol-remaining100-success-preservation-outer-v1'
DEST=E/'hol-remaining100-success-preserved-v1'
JOB=Path('/workspace/.proof-native/hol-remaining100-success-preservation-jobs-v1/20261210T183825-f20deeea39714eb5b272bd0fe4151d71')
pins={}; buffers={}; identities={}; started=datetime.datetime.now(datetime.timezone.utc).isoformat()
def ident(s): return {k:getattr(s,'st_'+k) for k in ('dev','ino','mode','nlink','size','mtime_ns','ctime_ns')}
def read(p,expected=None,retain=True):
    p=Path(p); assert p.is_absolute() and p.resolve(strict=True)==p and not p.is_symlink()
    for parent in p.parents: assert parent.resolve(strict=True)==parent and stat.S_ISDIR(parent.lstat().st_mode)
    before=ident(p.lstat()); assert stat.S_ISREG(before['mode']) and before['nlink']==1 and before['size']<=256*2**20
    h=hashlib.sha256(); chunks=[]
    with p.open('rb') as f:
        assert ident(os.fstat(f.fileno()))==before
        while b:=f.read(2**20):
            h.update(b)
            if retain: chunks.append(b)
        assert ident(os.fstat(f.fileno()))==before
    assert ident(p.lstat())==before; digest=h.hexdigest(); assert expected is None or digest==expected
    name=str(p); assert name not in pins or pins[name]==digest
    pins[name]=digest; identities[name]=before
    if retain: buffers[name]=b''.join(chunks)
    return digest
def ref(p): return {'path':str(p),'sha256':pins[str(p)]}
def doc(p): return ns['strict_json'](buffers[str(p)])
def selected(p,sha,names,globals_):
    read(p,sha); nodes=[n for n in ast.parse(buffers[str(p)]).body if isinstance(n,ast.FunctionDef) and n.name in names]
    assert {n.name for n in nodes}==set(names)
    exec(compile(ast.Module(body=nodes,type_ignores=[]),str(p),'exec'),globals_)
post=E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py'
ns={'json':json,'math':math,'re':re,'datetime':datetime,'shlex':shlex,'ROOT':str(R)}
selected(post,'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3',
         {'require','canon','same','strict_json','integer','utc','no_acceptance','validate_collection'},ns)
read(HERE/'tool-terminal-collection.json','274ba3eccf730be2a8c4431dd514e1129543f3a10a53d7c91a5f9ecedb3ff588')
read(E/'hol-remaining100-success-preservation-actual-tool-request-v1.json')
read(C/'hol-remaining100-success-preservation-outer-root-disposition-v2.json','f04153854775a9203de534c09431eeb6ce8aca006e6e1f5f33dba9304830fa26')
read(C/'hol-remaining100-success-preservation-root-source-review-v2.json','11dac5c15fbbc6e39c19baee6bde749ab8d2370524722cc624c12df8e215e768')
recipe_path=E/'hol-remaining100-success-preservation-source-v1/launch-recipe.json'
read(recipe_path,'4f54118ba48fe0bc6d0b4a87a45b2472a4890736b498babc7087bc1e99b0d1dc'); recipe=doc(recipe_path)
memberships={str(OUT):sorted(['launch-start.json','resources.json','runner-start.json','fresh-absence.json','input-observations.json','runner-combined-output.bin','outer-outcome.json']),str(JOB):sorted(['command.log','receipt.json','admission.json','request.json','final-memory.json','samples.jsonl']),str(DEST):sorted(['archive-manifest.json','inventory-before.json','inventory-after.json','whole-successful-producer-and-auditor.tar.gz'])}
for directory,names in memberships.items():
    assert sorted(p.name for p in Path(directory).iterdir())==names
    for n in names: read(Path(directory)/n,retain=not n.endswith('.tar.gz'))
outcome=doc(OUT/'outer-outcome.json'); collection=doc(HERE/'tool-terminal-collection.json')
assert collection['schema']=='hol_remaining100_success_preservation_actual_tool_terminal_collection_v1'
adapted=dict(collection,schema='hol_remaining100_completed_audit_actual_tool_terminal_collection_v1')
request=doc(E/'hol-remaining100-success-preservation-actual-tool-request-v1.json')
assert collection['start']['arguments']==request and collection['session_id']==72360
ns['validate_collection'](adapted,shlex.split(request['cmd']),outcome)
assert buffers[str(OUT/'outer-outcome.json')]==(ns['canon'](outcome)+'\n').encode()
assert outcome['outer_exit_code']==outcome['runner_exit_code']==0 and outcome['error'] is None
assert outcome['all_command_receipts_listed'] is True and outcome['unrecorded_child_group_identity'] is False
receipt=doc(JOB/'receipt.json'); assert pins[str(JOB/'receipt.json')]=='319cf5b82c5e44c9f7fad518db0c5891ba6c9cef2d07cad0f6c225e059eb0fd7'
assert outcome['receipt_refs']==[ref(JOB/'receipt.json')]
raw=buffers[str(OUT/'runner-combined-output.bin')]; envelope=outcome['runner_combined_output']
assert base64.b64decode(envelope['data'],validate=True)==raw and len(raw)==envelope['byte_count']==199
assert hashlib.sha256(raw).hexdigest()==envelope['sha256']==pins[str(OUT/'runner-combined-output.bin')]
assert ns['strict_json'](raw)=={'attempt':str(JOB),'status':receipt['status'],'failure':None}
assert receipt['inputs']==recipe['exact_input_sha256'] and receipt['command']==recipe['worker_command_argv']
assert receipt['expected_outputs']==recipe['expected_output_paths'] and set(receipt['outputs'])==set(recipe['expected_output_paths'])
assert receipt['status']=='command_passed_not_proof_accepted' and type(receipt['exit_code'])is int and receipt['exit_code']==0 and receipt['failure']is None
assert receipt['runner_sha256']==recipe['runner']['sha256'] and receipt['cwd']==str(R)
for path,digest in receipt['outputs'].items(): assert pins[path]==digest
for name,digest in receipt['evidence_files'].items(): assert pins[str(JOB/name)]==digest
for key in ('rss_cap_bytes','reserve_bytes','timeout_seconds','sampling_seconds'): assert receipt['policy'][key]==recipe['policy'][key]
for record in (outcome,receipt):
    assert record['proof_acceptance']is False and record['full_port_complete']is False
assert outcome['control_pids']==[46296,46299] and receipt['leader']['ppid']==46299
for key,pid,parent in [('launcher_identity',46296,46295),('runner_identity',46299,46296)]:
    row=outcome[key]; raw=row['raw_stat']; fields=raw.rstrip('\n').rpartition(') ')[2].split(' ')
    assert int(raw.split(' ',1)[0])==row['pid']==pid and int(fields[1])==row['ppid']==parent
    assert int(fields[2])==row['pgrp'] and int(fields[3])==row['session'] and int(fields[19])==row['start_ticks']
start=doc(OUT/'launch-start.json'); runner=doc(OUT/'runner-start.json')
assert start['launcher_identity']==outcome['launcher_identity'] and runner['runner_identity']==outcome['runner_identity']
assert start['command_argv']==recipe['runner_command_argv'] and runner['runner_pid']==46299
resource=C/'hol_remaining100_evidence_v3.py'; rn={'Path':Path,'math':math,'strict_json_loads':ns['strict_json']}
selected(resource,'b114c248e6b30c1b3f8c266684eee692cc1cc1e3e5493b8762dc1308329bd18a',
         {'natural','finite_seconds','memory_headroom','process_identity','verify_resource_evidence'},rn)
class Retained:
    def json(self,p): return doc(p)
    def lines(self,p):
        assert Path(p)==JOB/'samples.jsonl'
        return iter(buffers[str(p)].decode().splitlines(keepends=True))
samples=rn['verify_resource_evidence'](Retained(),JOB,receipt); assert samples>0
manifest=doc(DEST/'archive-manifest.json'); before=doc(DEST/'inventory-before.json'); after=doc(DEST/'inventory-after.json')
assert before==after and len(before)==manifest['members']==1645
assert pins[str(DEST/'inventory-before.json')]==pins[str(DEST/'inventory-after.json')]==manifest['inventory_before_sha256']==manifest['inventory_after_sha256']
archive=Path(manifest['archive']['path']); assert pins[str(archive)]==manifest['archive']['sha256'] and archive.stat().st_size==manifest['archive']['bytes']==150222118
assert manifest['accepted_HOL_replay_units_unchanged']==342 and manifest['tar_end_zero_padding_bytes']==9728
assert manifest['original_tool_terminal_collected']is False and manifest['original_parent_exit_reobserved']is False
assert manifest['standalone_full_prior_evidence_closure']is False and manifest['external_legacy_payloads_embedded']is False
for key in ('originals_unchanged','whole_selected_generation_preserved','single_gzip_envelope_crc_size_eof_checked','complete_tar_membership_bytes_metadata_checked'): assert manifest[key]is True
for key in ('compiler_launch_authorized','proof_acceptance','full_port_complete'): assert manifest[key]is False
read(Path(__file__))
for path,digest in list(pins.items()):
    before_id=dict(identities[path]);read(path,digest,retain=False);assert identities[path]==before_id
for directory,names in memberships.items(): assert sorted(p.name for p in Path(directory).iterdir())==names
report={'schema':'hol_remaining100_success_preservation_root_evidence_observation_v1','issuer':'root','started_utc':started,'finished_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'finite collected terminal receipt resource and output hash consistency; archive not decoded independently','checked_files':dict(sorted(pins.items())),'input_identities':identities,'directory_membership':memberships,'all_inputs_reread_unchanged':True,'tool_collection':ref(HERE/'tool-terminal-collection.json'),'archive':manifest['archive'],'receipt':ref(JOB/'receipt.json'),'archive_manifest':ref(DEST/'archive-manifest.json'),'source_root_review':ref(C/'hol-remaining100-success-preservation-root-source-review-v2.json'),'actual_tool_session':72360,'actual_tool_exit_code':0,'complete_start_poll_terminal_checked':True,'raw_resource_sample_count':samples,'sampled_peak_group_rss_bytes':receipt['sampled_peak_group_rss_bytes'],'minimum_headroom_bytes':receipt['minimum_headroom_bytes'],'elapsed_seconds':receipt['elapsed_seconds'],'leader':receipt['leader'],'control_pids':outcome['control_pids'],'launcher_identity':outcome['launcher_identity'],'runner_identity':outcome['runner_identity'],'independent_archive_decoding_complete':False,'portable_parts_complete':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
target=HERE/'root-evidence-observation.json'
with target.open('x')as f:json.dump(report,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'observation':str(target),'sha256':hashlib.sha256(target.read_bytes()).hexdigest(),'files':len(pins),'resource_samples':samples,'archive_bytes':manifest['archive']['bytes'],'leader':receipt['leader'],'controls':outcome['control_pids'],'proof_acceptance':False,'full_port_complete':False}))
