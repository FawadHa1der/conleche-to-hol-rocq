"""Root actual transcript/receipt/inventory review and archive digest check."""
import datetime,hashlib,json,shlex,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=E/'persistent-string-promotion-generation4-preservation-actual-v2';D=E/'persistent-string-promotion-failure-v4';checked={}
def raw(p,h=None):
 p=Path(p);s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1
 b=p.read_bytes();digest=hashlib.sha256(b).hexdigest();assert h is None or h==digest,(str(p),digest,h);checked[str(p)]=digest;return b
def doc(p,h=None):return json.loads(raw(p,h))
col=doc(O/'tool-terminal-collection.json');out=doc(O/'outer-outcome.json');recipe=doc(E/'persistent-string-promotion-generation4-preservation-source-v2/launch-recipe.json','6f94128892e8c996e822b0db07c5895427545efd2a01e480d36ce9f78c28e4dd')
template=doc(E/'persistent-string-promotion-generation4-preservation-root-source-v3/command-template.json','339b2864c00660091f5ec522157b3339ff09a50ee1df1d564a04d5629d371b38');argv=list(template['argv']);assert argv[-1]is None;argv[-1]='67d4c84b6e8ae3c197cf4621c175e8f3801aad53b257e1ba706e227d5de856f3'
assert set(col)==set('schema recorded_utc session_id tool arguments tool_result start collections direct_tool_terminal_collected proof_acceptance full_port_complete'.split())and col['schema']==template['actual_tool_collection_schema']and col['session_id']==46479 and col['direct_tool_terminal_collected']is True
calls=[col['start'],*col['collections']];assert len(calls)==3 and [x['tool_result']['chunk_id']for x in calls]==['6813f6','9b3c56','8fda98']
assert calls[0]['tool']=='exec_command'and calls[0]['arguments']['cmd']==shlex.join(argv)and calls[0]['arguments']['workdir']==str(R)
for i,x in enumerate(calls):
 v=x['tool_result'];assert type(v['output'])is str
 if i:assert x['tool']=='write_stdin'and x['arguments']['session_id']==46479 and x['arguments'].get('chars','')==''
 if i<2:assert v['session_id']==46479 and 'exit_code'not in v
 else:assert type(v['exit_code'])is int and v['exit_code']==0 and 'session_id'not in v
for k in ('tool','arguments','tool_result'):assert col[k]==calls[-1][k]
assert ''.join(x['tool_result']['output']for x in calls)==json.dumps(out,sort_keys=True)+'\n'
assert out['schema']==template['outer_outcome_schema']and out['outer_exit_code']==0 and out['runner_status']=='command_passed_not_proof_accepted'
A=Path(out['attempt']);receipt=doc(A/'receipt.json','77097b69ef49a9cdee2c5e3482a298bee7338480bd5ec463bfed614c7a32738e')
assert receipt['status']=='command_passed_not_proof_accepted'and receipt['exit_code']==0 and receipt['failure']is None
assert receipt['command']==out['command_argv']==recipe['worker_command_argv']and receipt['cwd']==str(R)
assert all(receipt['inputs'].get(p)==h for p,h in recipe['exact_input_sha256'].items())
assert receipt['expected_outputs']==recipe['expected_output_paths']and set(receipt['outputs'])==set(recipe['expected_output_paths'])
for n,h in receipt['evidence_files'].items():raw(A/n,h)
request=doc(A/'request.json');assert request['command']==receipt['command']
samples=[json.loads(x)for x in raw(A/'samples.jsonl').splitlines()];assert len(samples)==120
assert all(s['memory']['effective_headroom_bytes']>=7*2**30 and sum(x['rss_bytes']for x in s['members'])<=2*2**30 for s in samples)
assert receipt['elapsed_seconds']<600 and receipt['sampled_peak_group_rss_bytes']<=2*2**30 and receipt['minimum_headroom_bytes']>=7*2**30
manifest=doc(D/'archive-manifest.json','3565a313c966290fb2274003f33e1fafd3edd234743d8702bbabbf1881135608')
before_raw=raw(D/'inventory-before.json',manifest['inventory_before_sha256']);after_raw=raw(D/'inventory-after.json',manifest['inventory_after_sha256']);assert before_raw==after_raw;inv=json.loads(before_raw)
assert len(inv)==manifest['members']==13339 and manifest['whole_generation_preserved']is True and manifest['originals_unchanged']is True and manifest['single_gzip_envelope_crc_size_eof_checked']is True and manifest['tar_end_zero_padding_bytes']==5120
assert manifest['outer_session']==35992 and manifest['outer_exit_code']==1 and manifest['successful_markers']==687 and manifest['original_partial_reuse']==577 and manifest['fresh_compiles']==110
generation={k:v for k,v in inv.items()if k=='generation'or k.startswith('generation/')};assert sum(x['kind']=='file'for x in generation.values())==12391 and sum(x['kind']=='directory'for x in generation.values())==716 and sum(x['size']for x in generation.values()if x['kind']=='file')==97118530
old=E/'pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v';raw(old,'5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f')
for k in ['generation/AguaLArenaPoolCopy0Loop.v','controls/workspace/conleche-to-hol-rocq/rocq/AguaLArenaPoolCopy0Loop.v']:assert inv[k]['sha256']==checked[str(old)]
failed=doc(E/'persistent-string-promotion-generation4-preservation-actual-v1/failed-attempt/receipt.json','7913e021c483272f29a7fd9a73386cf668c54eb3c5105319853a95a861ddebd9')
build=Path('/workspace/.proof-native/linux-persistent-string-promotion-v4')
def member(path):
 p=Path(path);return 'generation/'+str(p.relative_to(build))if p.is_relative_to(build)else'controls/'+str(p).lstrip('/')
assert len(failed['inputs'])==1028 and all(inv[member(p)]['sha256']==h for p,h in failed['inputs'].items())
assert all(inv[member(p)]['sha256']==h for p,h in manifest['pins'].items())
archive=Path(manifest['archive']['path']);assert archive.lstat().st_size==manifest['archive']['bytes']==44581916
with archive.open('rb')as f:archive_digest=hashlib.file_digest(f,'sha256').hexdigest()
assert archive_digest==manifest['archive']['sha256']=='8d273cca4b401d34896fe8e0f641aaafc0d9d306640fa98aea4847741e43e499';checked[str(archive)]=archive_digest
assert all(receipt['outputs'][str(D/n)]==checked[str(D/n)]for n in ('archive-manifest.json','inventory-before.json','inventory-after.json','whole-failed-generation.tar.gz'))
worker_stdout={'manifest':str(D/'archive-manifest.json'),'manifest_sha256':checked[str(D/'archive-manifest.json')],'archive':{k:manifest['archive'][k]for k in ('path','sha256','bytes')},'members':manifest['members']};assert raw(A/'command.log').decode()==json.dumps(worker_stdout)+'\n'
pf=doc(O/'preflight.json');assert len(pf['group_absence']['groups'])==350 and len(pf['required_absent_pids'])==29 and not any(pf['group_absence'][k]for k in ('members','errors','disappeared'))
for x in (manifest,receipt,out,col):assert x['proof_acceptance']is False and x['full_port_complete']is False
ret=O/'retained-attempt';ret.mkdir(exist_ok=False);copies={}
for p in sorted(A.iterdir()):
 b=raw(p);q=ret/p.name;q.open('xb').write(b);copies[str(p)]={'path':str(q),'sha256':checked[str(p)]}
p=C/'persistent-string-promotion-generation4-preservation-root-actual-review-v1.json';rows=[x for x in pf['launcher_observed_ancestry']if x['pid']!=599]
d={'schema':'promotion_generation4_preservation_root_actual_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_files':checked,'retained_attempt_files':copies,'actual_tool_session':46479,'actual_terminal_chunk':'8fda98','actual_terminal_exit_code':0,'full_actual_dispatch_start_all_polls_terminal_verified':True,'archive_digest_rechecked':True,'archive_independently_decoded_by_root':False,'complete_archive_readback_basis':'Exact reviewed worker executed under linux_job and completed all member/content/metadata checks, gzip CRC/EOF and tar padding, plus full unchanged before/after inventory. Root verified actual transcript, receipt and retained metadata and separately rehashed archive bytes.','archive':manifest['archive'],'archive_manifest_sha256':checked[str(D/'archive-manifest.json')],'archive_member_count':13339,'complete_failed_archive_1028_input_coverage_verified':True,'whole_failed_generation_preserved':True,'originals_unchanged_during_preservation':True,'source_repair_may_follow':True,'new_worker_leader':receipt['leader'],'new_control_rows':rows,'required_next_history_groups':351,'required_next_control_count':33,'current_absence_observed_by_this_review':False,'failed_generation_usable_as_origin':False,'kernel_audit_performed':False,'proof_acceptance':False,'full_port_complete':False}
with p.open('x')as f:json.dump(d,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'root_actual_review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'archive_bytes':44581916,'members':13339,'new_controls':[x['pid']for x in rows],'source_repair_may_follow':True,'full_port_complete':False}))
