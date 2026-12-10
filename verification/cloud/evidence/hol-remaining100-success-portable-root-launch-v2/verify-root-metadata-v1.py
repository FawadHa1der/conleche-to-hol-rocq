"""Finite root metadata review; no archive decoding or operational job."""
import ast, base64, datetime, hashlib, json, math, os, re, shlex, stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq'); C=R/'verification/cloud'; E=C/'evidence'
HERE=E/'hol-remaining100-success-portable-root-launch-v2'
OUT=E/'hol-remaining100-success-portable-outer-v1'
DEST=E/'hol-remaining100-success-portable-parts-v1'
JOB=Path('/workspace/.proof-native/hol-remaining100-success-portable-jobs-v1/20261210T193131-f8900a0be951401b86b5876538ddcc53')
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
read(HERE/'tool-terminal-collection.json','4bd52bf413d2c8e82fd7e6dc911573c6ef8b67d9b963a500543d1ae731610348')
read(E/'hol-remaining100-success-portable-actual-tool-request-v2.json')
read(C/'hol-remaining100-success-portable-outer-root-disposition-v2.json','b8de393a31123cba395a258f2e0fc2419388a0c7d51998698e41d010000e505a')
read(C/'hol-remaining100-success-portable-outer-root-source-review-v2.json','5f830a7e6894ec39c060a937e49a0a2751a69990365a426f0e4d22e5c288cad3')
recipe_path=E/'hol-remaining100-success-portable-binding-v1/root-concrete-recipe.json'
read(recipe_path,'4993ae0aa073d6d6bd7898a3b00cbe7ea8099d5e1be04d85714fcf21eb487579'); recipe=doc(recipe_path)
memberships={str(OUT):sorted(['launch-start.json','resources.json','runner-start.json','fresh-absence.json','input-observations.json','runner-combined-output.bin','outer-outcome.json']),str(JOB):sorted(['command.log','receipt.json','admission.json','request.json','final-memory.json','samples.jsonl']),str(DEST):sorted(['independent-verification.json','parts-manifest.json']+['whole-successful-producer-and-auditor.tar.gz.part-'+str(i).zfill(3) for i in range(3)])}
for directory,names in memberships.items():
    assert sorted(p.name for p in Path(directory).iterdir())==names
    for n in names: read(Path(directory)/n,retain=('.part-' not in n))
outcome=doc(OUT/'outer-outcome.json'); collection=doc(HERE/'tool-terminal-collection.json')
assert collection['schema']=='hol_remaining100_success_portable_actual_tool_terminal_collection_v1'
adapted=dict(collection,schema='hol_remaining100_completed_audit_actual_tool_terminal_collection_v1')
request=doc(E/'hol-remaining100-success-portable-actual-tool-request-v2.json')
assert collection['start']['arguments']==request and collection['session_id']==87689
ns['validate_collection'](adapted,shlex.split(request['cmd']),outcome)
assert buffers[str(OUT/'outer-outcome.json')]==(ns['canon'](outcome)+'\n').encode()
assert outcome['outer_exit_code']==outcome['runner_exit_code']==0 and outcome['error'] is None
assert outcome['all_command_receipts_listed'] is True and outcome['unrecorded_child_group_identity'] is False
receipt=doc(JOB/'receipt.json'); assert pins[str(JOB/'receipt.json')]=='44dd063a918cc1e5935c83691cf2aff100ac5c40d34c3f5d51041d56856aafb9'
assert outcome['receipt_refs']==[ref(JOB/'receipt.json')]
raw=buffers[str(OUT/'runner-combined-output.bin')]; envelope=outcome['runner_combined_output']
assert base64.b64decode(envelope['data'],validate=True)==raw and len(raw)==envelope['byte_count']==195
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
assert outcome['control_pids']==[55343,55347] and receipt['leader']['ppid']==55347
for key,pid,parent in [('launcher_identity',55343,55342),('runner_identity',55347,55343)]:
    row=outcome[key]; raw=row['raw_stat']; fields=raw.rstrip('\n').rpartition(') ')[2].split(' ')
    assert int(raw.split(' ',1)[0])==row['pid']==pid and int(fields[1])==row['ppid']==parent
    assert int(fields[2])==row['pgrp'] and int(fields[3])==row['session'] and int(fields[19])==row['start_ticks']
start=doc(OUT/'launch-start.json'); runner=doc(OUT/'runner-start.json')
assert start['launcher_identity']==outcome['launcher_identity'] and runner['runner_identity']==outcome['runner_identity']
assert start['command_argv']==recipe['runner_command_argv'] and runner['runner_pid']==55347
resource=C/'hol_remaining100_evidence_v3.py'; rn={'Path':Path,'math':math,'strict_json_loads':ns['strict_json']}
selected(resource,'b114c248e6b30c1b3f8c266684eee692cc1cc1e3e5493b8762dc1308329bd18a',
         {'natural','finite_seconds','memory_headroom','process_identity','verify_resource_evidence'},rn)
class Retained:
    def json(self,p): return doc(p)
    def lines(self,p):
        assert Path(p)==JOB/'samples.jsonl'
        return iter(buffers[str(p)].decode().splitlines(keepends=True))
samples=rn['verify_resource_evidence'](Retained(),JOB,receipt); assert samples>0
manifest=doc(DEST/'parts-manifest.json'); verification=doc(DEST/'independent-verification.json')
assert pins[str(DEST/'parts-manifest.json')]=='e6319047e16c795e31e86c79cc17b5b8bbe233a7c618821f8a842b2e29b473ed'
assert pins[str(DEST/'independent-verification.json')]=='b35dfd0504a8f86d0b3282ed771ef7e7ae62f0d783b17dcc1883d3d0c36b63a3'
whole=manifest['original_archive']; archive=Path(whole['path']);read(archive,whole['sha256'],retain=False)
assert identities[str(archive)]['size']==whole['bytes']==150222118
assert verification['tar']=={'members':1645,'file_bytes':642351669,'last_payload_end':645325312}
assert verification['gzip_inflated_bytes']==645335040 and verification['terminal_zero_padding_bytes']==9728
assert verification['accepted_HOL_replay_units_unchanged']==342
for key in ('single_gzip_crc_size_eof_and_no_trailing_member','every_tar_member_kind_metadata_and_payload_verified','original_archive_unchanged'):assert verification[key] is True
for value in (manifest,verification):
 for key in ('original_tool_terminal_collected','original_parent_exit_reobserved','standalone_full_prior_evidence_closure','compiler_launch_authorized','proof_acceptance','full_port_complete','kernel_executed','usable_as_origin'):assert value[key] is False
 assert value['original42729_terminal_still_lost'] is True
assert manifest['external_legacy_payloads']==verification['external_legacy_payloads']
assert manifest['verification']=={'name':'independent-verification.json','sha256':pins[str(DEST/'independent-verification.json')]}
assert manifest['part_target_bytes']==48*2**20 and manifest['part_ceiling_bytes']==50*2**20
assert len(manifest['parts'])==3
concat=hashlib.sha256(); total=0
for i,row in enumerate(manifest['parts']):
 assert set(row)=={'index','name','bytes','sha256'} and type(row['index']) is int and row['index']==i
 assert row['name']=='whole-successful-producer-and-auditor.tar.gz.part-'+str(i).zfill(3)
 assert row['bytes']==[50331648,50331648,49558822][i]
 p=DEST/row['name'];assert pins[str(p)]==row['sha256'] and identities[str(p)]['size']==row['bytes']
 with p.open('rb') as stream:
  while chunk:=stream.read(2**20):concat.update(chunk);total+=len(chunk)
assert total==whole['bytes'] and concat.hexdigest()==whole['sha256']
assert manifest['concatenation']=={'bytes':total,'sha256':concat.hexdigest(),'materialized_combined_copy':False}
for path,digest in recipe['exact_input_sha256'].items():read(path,digest,retain=False)
read(Path(__file__))
for path,digest in list(pins.items()):
    before_id=dict(identities[path]);read(path,digest,retain=False);assert identities[path]==before_id
for directory,names in memberships.items(): assert sorted(p.name for p in Path(directory).iterdir())==names
report={'schema':'hol_remaining100_success_portable_root_evidence_observation_v1','issuer':'root','started_utc':started,'finished_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'finite actual decoder terminal, receipt, resources, output hashes and ordered raw part reconstruction; no additional archive parser','checked_files':dict(sorted(pins.items())),'input_identities':identities,'directory_membership':memberships,'all_inputs_reread_unchanged':True,'tool_collection':ref(HERE/'tool-terminal-collection.json'),'archive':whole,'receipt':ref(JOB/'receipt.json'),'parts_manifest':ref(DEST/'parts-manifest.json'),'verification_report':ref(DEST/'independent-verification.json'),'source_root_review':ref(C/'hol-remaining100-success-portable-outer-root-source-review-v2.json'),'actual_tool_session':87689,'actual_tool_exit_code':0,'complete_start_poll_terminal_checked':True,'raw_resource_sample_count':samples,'sampled_peak_group_rss_bytes':receipt['sampled_peak_group_rss_bytes'],'minimum_headroom_bytes':receipt['minimum_headroom_bytes'],'elapsed_seconds':receipt['elapsed_seconds'],'leader':receipt['leader'],'control_pids':outcome['control_pids'],'launcher_identity':outcome['launcher_identity'],'runner_identity':outcome['runner_identity'],'collected_independent_decoder_report_complete':True,'portable_parts_byte_reconstruction_verified':True,'independent_actual_review_complete':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
target=HERE/'root-evidence-observation.json'
with target.open('x')as f:json.dump(report,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'observation':str(target),'sha256':hashlib.sha256(target.read_bytes()).hexdigest(),'files':len(pins),'resource_samples':samples,'archive_bytes':whole['bytes'],'leader':receipt['leader'],'controls':outcome['control_pids'],'proof_acceptance':False,'full_port_complete':False}))
