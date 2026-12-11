"""Root actual terminal, receipt, inventory and archive-digest review; no archive decoding."""
import ast,datetime,hashlib,json,shlex,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq'); C=R/'verification/cloud'; E=C/'evidence'
O=E/'persistent-string-promotion-generation6-preservation-actual-v1';D=E/'persistent-string-promotion-failure-v6';checked={}
def raw(p,h=None):
 p=Path(p);s=p.lstat();assert p.resolve(strict=True)==p and stat.S_ISREG(s.st_mode) and s.st_nlink==1
 b=p.read_bytes();a=p.lstat();assert all(getattr(s,k)==getattr(a,k) for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'))
 digest=hashlib.sha256(b).hexdigest();assert h is None or h==digest,(str(p),digest,h);checked[str(p)]=digest;return b
def doc(p,h=None):return json.loads(raw(p,h))
col=doc(O/'tool-terminal-collection.json','5b45a79f193e9004ea888d973f28757480c5c4839f92c9636e9c4083f3fa22dd')
out=doc(O/'outer-outcome.json','ffdda52095399e6ba76d46381c79c619f9a99cb8c807b08cd2f3640d549d2552')
recipe=doc(E/'persistent-string-promotion-generation6-preservation-source-v1/launch-recipe.json','19da67073ad42495ca5d6ffd0618a20ce43ff9a0828510d0e8cf559e3814893c')
template=doc(E/'persistent-string-promotion-generation6-preservation-root-source-v1/command-template.json','622cc4058f5355dd5b8b78c948b1cc53b4c0366ec7fb554c48aa49f9b0e71edf')
argv=list(template['argv']);assert argv[-1]is None;argv[-1]='2fdd390351b860e35b6fcb18d60b4d067cec0199f0689e95ac4ebf684d12c813'
sourcepath=E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py'
source=raw(sourcepath,'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3').decode();ns={'__name__':'pure_root_terminal_validation'}
exec(compile(source,str(sourcepath),'exec'),ns)
fn=next(n for n in ast.parse(source).body if isinstance(n,ast.FunctionDef) and n.name=='validate_collection');text=ast.get_source_segment(source,fn)
for a,b in [('hol_remaining100_completed_audit_actual_tool_terminal_collection_v1','promotion_generation6_preservation_actual_tool_terminal_collection_v1'),("canon(outcome) + '\\n'","json.dumps(outcome,sort_keys=True,allow_nan=False) + '\\n'")]:
 assert text.count(a)==1; text=text.replace(a,b)
exec(compile(text,'<explicit generation6 schema and stdout adapter>','exec'),ns);ns['validate_collection'](col,argv,out)
calls=[col['start'],*col['collections']];assert col['session_id']==20696 and [x['tool_result']['chunk_id']for x in calls]==['b61bf2','656fe3','27611d']
assert set(out)==set('schema started_utc finished_utc outer_exit_code status command_argv attempt receipt_sha256 runner_status proof_acceptance usable_as_origin full_port_complete'.split())
assert out['schema']==template['outer_outcome_schema'] and out['outer_exit_code']==0 and out['status']==out['runner_status']=='command_passed_not_proof_accepted'
A=Path(out['attempt']);receipt=doc(A/'receipt.json','0f256052649ed82032bb07b883967eb8b310b474523e5e067f21b7c6ca9f0524')
assert out['receipt_sha256']==checked[str(A/'receipt.json')]
assert receipt['status']=='command_passed_not_proof_accepted' and receipt['exit_code']==0 and receipt['failure']is None
assert receipt['command']==out['command_argv']==recipe['worker_command_argv'] and receipt['cwd']==str(R)
root_source=doc(argv[-2],argv[-1]);pf=doc(O/'preflight.json','6eabe54c105d830fd88178a73e10e519441bd600e4777de27ae3d64e5237e26e')
for p,h in pf['checked_inputs'].items():raw(p,h)
expected_inputs=dict(pf['checked_inputs'])
for p in (O/'preflight.json',O/'launch-start.json',O/'group-absence.json'):raw(p);expected_inputs[str(p)]=checked[str(p)]
assert receipt['inputs']==expected_inputs and len(receipt['inputs'])==3153
assert all(receipt['inputs'].get(p)==h for p,h in recipe['exact_input_sha256'].items())
assert receipt['runner_sha256']=='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6' and receipt['executable']==recipe['python']
assert set(receipt['evidence_files'])==set('admission.json command.log final-memory.json request.json samples.jsonl'.split())
for n,h in receipt['evidence_files'].items():raw(A/n,h)
request=doc(A/'request.json');assert request['inputs']==receipt['inputs'] and request['command']==receipt['command']
samples=[json.loads(x)for x in raw(A/'samples.jsonl').splitlines()];assert samples
admission=doc(A/'admission.json');assert admission['effective_headroom_bytes']>=9*2**30
heads=[admission['effective_headroom_bytes']]+[s['memory']['effective_headroom_bytes']for s in samples]
rss=[sum(x['rss_bytes']for x in s['members'])for s in samples]
assert min(heads)==receipt['minimum_headroom_bytes']>=7*2**30 and max(rss)==receipt['sampled_peak_group_rss_bytes']<=2*2**30
assert receipt['elapsed_seconds']<600 and receipt['policy']['timeout_seconds']==600 and receipt['policy']['rss_cap_bytes']==2*2**30 and receipt['policy']['reserve_bytes']==7*2**30
assert receipt['leader']=={'pgrp':138483,'pid':138483,'ppid':138480,'rss_bytes':0,'start_ticks':5099898,'state':'R'}
manifest=doc(D/'archive-manifest.json');before=raw(D/'inventory-before.json',manifest['inventory_before_sha256']);assert before==raw(D/'inventory-after.json',manifest['inventory_after_sha256']);inv=json.loads(before)
assert len(inv)==manifest['members']==13343 and manifest['whole_generation_preserved']is True and manifest['originals_unchanged']is True
assert manifest['single_gzip_envelope_crc_size_eof_checked']is True and manifest['tar_end_zero_padding_bytes']==2560
assert manifest['outer_session']==70628 and manifest['outer_exit_code']==1 and manifest['successful_markers']==689 and manifest['original_partial_reuse']==577 and manifest['fresh_compiles']==112
gen=[v for k,v in inv.items()if k=='generation'or k.startswith('generation/')]
assert sum(x['kind']=='file'for x in gen)==12411 and sum(x['kind']=='directory'for x in gen)==718 and sum(x['size']for x in gen if x['kind']=='file')==99063667
build=Path('/workspace/.proof-native/linux-persistent-string-promotion-v6')
def member(path):
 p=Path(path);return 'generation/'+str(p.relative_to(build))if p.is_relative_to(build)else'controls/'+str(p).lstrip('/')
assert len(manifest['pins'])==3112 and all(inv[member(p)]['sha256']==h for p,h in manifest['pins'].items())
old=R/'rocq/AguaLArenaPoolCopy0.v';raw(old,'51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d')
for p in (R/'rocq/AguaLArenaPoolCopy0.v',build/'AguaLArenaPoolCopy0.v'):assert inv[member(p)]['sha256']==checked[str(old)]
result=doc(build/'partial-extension-result.json');failed_inputs={};assert len(result['commands'])==115
for cmd in result['commands']:
 rec=doc(cmd['receipt'],cmd['receipt_sha256'])
 for p,h in rec['inputs'].items():assert inv[member(p)]['sha256']==h;failed_inputs[p]=h
assert len(failed_inputs)==951
archive=Path(manifest['archive']['path']);assert archive==D/'whole-failed-generation.tar.gz'
raw(archive,'4ff6cd1dfdd2616712baccdf905d72029bbcadb97155f1ec2265d909668feb19');assert archive.stat().st_size==manifest['archive']['bytes']==47944859
assert receipt['outputs']=={str(D/n):checked[str(D/n)]for n in ('inventory-before.json','inventory-after.json','whole-failed-generation.tar.gz','archive-manifest.json')}
assert receipt['expected_outputs']==recipe['expected_output_paths'] and set(receipt['expected_outputs'])==set(receipt['outputs'])
expected_stdout={'manifest':str(D/'archive-manifest.json'),'manifest_sha256':checked[str(D/'archive-manifest.json')],'archive':{k:manifest['archive'][k]for k in ('path','sha256','bytes')},'members':13343}
assert raw(A/'command.log').decode()==json.dumps(expected_stdout)+'\n'
scan=pf['group_absence'];assert len(scan['groups'])==582 and len(pf['required_absent_pids'])==47 and not any(scan[k]for k in ('members','errors','disappeared'))
assert not set(pf['required_absent_pids'])&{x['pid']for x in scan['observations']}
chain=pf['launcher_observed_ancestry'];assert [x['pid']for x in chain]==[138480,138479,138478,138476,599]
for x,y in zip(chain,chain[1:]):assert x['ppid']==y['pid']
rows=chain[:-1]
for x in (manifest,receipt,out,col):assert x['proof_acceptance']is False and x['full_port_complete']is False
assert manifest['kernel_executed']is manifest['usable_as_origin']is out['usable_as_origin']is False
ret=O/'retained-attempt';ret.mkdir(exist_ok=False);copies={}
for p in sorted(A.iterdir()):
 b=raw(p);q=ret/p.name;q.open('xb').write(b);copies[str(p)]={'path':str(q),'sha256':checked[str(p)]}
raw(Path(__file__))
p=C/'persistent-string-promotion-generation6-preservation-root-actual-review-v1.json'
d={'schema':'promotion_generation6_preservation_root_actual_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_files':checked,'retained_attempt_files':copies,'actual_tool_session':20696,'actual_terminal_chunk':'27611d','actual_terminal_exit_code':0,'full_actual_dispatch_start_all_polls_terminal_verified':True,'archive_digest_rechecked':True,'archive_independently_decoded_by_root':False,'complete_archive_readback_basis':'Exact reviewed workerc084 executed under linux_job; completed every member/content/metadata check, gzip CRC/EOF/tar padding and all three inventories. Root verified full actual terminal, receipt, raw resource evidence, complete inventories and separately rehashed archive. Root did not decode archive payload.','archive':manifest['archive'],'archive_manifest_sha256':checked[str(D/'archive-manifest.json')],'archive_member_count':13343,'complete_failed_receipt_951_input_coverage_verified':True,'actual_archive_runner_inputs_hashed':3153,'raw_resource_samples':len(samples),'sampled_peak_group_rss_bytes':max(rss),'minimum_observed_headroom_bytes':min(heads),'whole_failed_generation_preserved':True,'originals_unchanged_during_preservation':True,'source_repair_may_follow_after_independent_review':True,'new_worker_leader':receipt['leader'],'new_control_rows':rows,'required_next_history_groups':583,'required_next_control_count':51,'per_poll_local_recorded_utc_available':True,'per_poll_clock_chronology_claimed':True,'terminal_validation_variant':'unchanged strict timed validator with only schema and stdout encoding specialization','current_absence_observed_by_this_review':False,'failed_generation_usable_as_origin':False,'kernel_audit_performed':False,'proof_acceptance':False,'full_port_complete':False}
with p.open('x')as f:json.dump(d,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'root_actual_review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'archive_bytes':47944859,'members':13343,'resource_samples':len(samples),'new_controls':[x['pid']for x in rows],'full_port_complete':False}))
