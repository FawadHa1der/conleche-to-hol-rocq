"""Root actual terminal, receipt, inventory and archive-digest review; no archive decoding."""
import ast,datetime,hashlib,json,shlex,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq'); C=R/'verification/cloud'; E=C/'evidence'
O=E/'persistent-string-promotion-generation7-preservation-actual-v1';D=E/'persistent-string-promotion-failure-v7';checked={}
def raw(p,h=None):
 p=Path(p);s=p.lstat();assert p.resolve(strict=True)==p and stat.S_ISREG(s.st_mode) and s.st_nlink==1
 b=p.read_bytes();a=p.lstat();assert all(getattr(s,k)==getattr(a,k) for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'))
 digest=hashlib.sha256(b).hexdigest();assert h is None or h==digest,(str(p),digest,h);checked[str(p)]=digest;return b
def doc(p,h=None):return json.loads(raw(p,h))
col=doc(O/'tool-terminal-collection.json','9f70f030d380889cf8619ab8b7e0da7d75363db92cba6378cbb200e528eca034')
out=doc(O/'outer-outcome.json','c8ef0fa9bb860a6cf3f2cfbe4e88990f03cdb0a11016480f08045f41ed7484e0')
recipe=doc(E/'persistent-string-promotion-generation7-preservation-source-v1/launch-recipe.json','bf55e265b5bdcd5f4c46de8ae8860bf085ef0b9039ba12c6484b40f02bc17793')
template=doc(E/'persistent-string-promotion-generation7-preservation-root-source-v1/command-template.json','85c69ab92a684198eb4508bad9fae1d8c700ccd21b60568b7f4373f1f676abb9')
argv=list(template['argv']);assert argv[-1]is None;argv[-1]='29d1eac89f426781d0d6c8f393865c339e80664394f4814a61cb0d1f722ca9ac'
sourcepath=E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py'
source=raw(sourcepath,'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3').decode();ns={'__name__':'pure_root_terminal_validation'}
exec(compile(source,str(sourcepath),'exec'),ns)
fn=next(n for n in ast.parse(source).body if isinstance(n,ast.FunctionDef) and n.name=='validate_collection');text=ast.get_source_segment(source,fn)
for a,b in [('hol_remaining100_completed_audit_actual_tool_terminal_collection_v1','promotion_generation7_preservation_actual_tool_terminal_collection_v1'),("canon(outcome) + '\\n'","json.dumps(outcome,sort_keys=True,allow_nan=False) + '\\n'")]:
 assert text.count(a)==1; text=text.replace(a,b)
def exact_all_quoted(argv):
 return ' '.join(chr(39)+s.replace(chr(39),chr(39)+chr(92)+chr(39)+chr(39))+chr(39)for s in argv)
ns['exact_all_quoted']=exact_all_quoted
before="args['cmd'] == shlex.join(argv)";after="args['cmd'] == exact_all_quoted(argv) and shlex.split(args['cmd']) == argv"
assert text.count(before)==1;text=text.replace(before,after)
assert col['start']['arguments']['cmd']==exact_all_quoted(argv)
assert shlex.split(col['start']['arguments']['cmd'])==argv
exec(compile(text,'<explicit generation7 schema stdout and exact shell-quoting adapter>','exec'),ns);ns['validate_collection'](col,argv,out)
calls=[col['start'],*col['collections']];assert col['session_id']==87576 and [x['tool_result']['chunk_id']for x in calls]==['c4b467','8c90a4','9565ee']
assert set(out)==set('schema started_utc finished_utc outer_exit_code status command_argv attempt receipt_sha256 runner_status proof_acceptance usable_as_origin full_port_complete'.split())
assert out['schema']==template['outer_outcome_schema'] and out['outer_exit_code']==0 and out['status']==out['runner_status']=='command_passed_not_proof_accepted'
A=Path(out['attempt']);receipt=doc(A/'receipt.json','82921bae04938c87375ab977d00f03480fe921afe40e1d13319c01d1161c91ad')
assert out['receipt_sha256']==checked[str(A/'receipt.json')]
assert receipt['status']=='command_passed_not_proof_accepted' and receipt['exit_code']==0 and receipt['failure']is None
assert receipt['command']==out['command_argv']==recipe['worker_command_argv'] and receipt['cwd']==str(R)
root_source=doc(argv[-2],argv[-1]);pf=doc(O/'preflight.json','f6826fb643abfde31c990c0de591df62cc846bdf741f4dcbd4be8a271f03d14d')
for p,h in pf['checked_inputs'].items():raw(p,h)
expected_inputs=dict(pf['checked_inputs'])
for p in (O/'preflight.json',O/'launch-start.json',O/'group-absence.json'):raw(p);expected_inputs[str(p)]=checked[str(p)]
assert receipt['inputs']==expected_inputs and len(receipt['inputs'])==3218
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
assert receipt['leader']=={'pgrp':170841,'pid':170841,'ppid':170838,'rss_bytes':0,'start_ticks':6284786,'state':'R'}
manifest=doc(D/'archive-manifest.json');before=raw(D/'inventory-before.json',manifest['inventory_before_sha256']);assert before==raw(D/'inventory-after.json',manifest['inventory_after_sha256']);inv=json.loads(before)
assert len(inv)==manifest['members']==13392 and manifest['whole_generation_preserved']is True and manifest['originals_unchanged']is True
assert manifest['single_gzip_envelope_crc_size_eof_checked']is True and manifest['tar_end_zero_padding_bytes']==4096
assert manifest['outer_session']==48634 and manifest['outer_exit_code']==1 and manifest['successful_markers']==692 and manifest['original_partial_reuse']==577 and manifest['fresh_compiles']==115
gen=[v for k,v in inv.items()if k=='generation'or k.startswith('generation/')]
assert sum(x['kind']=='file'for x in gen)==12441 and sum(x['kind']=='directory'for x in gen)==721 and sum(x['size']for x in gen if x['kind']=='file')==97433822
build=Path('/workspace/.proof-native/linux-persistent-string-promotion-v7')
def member(path):
 p=Path(path);return 'generation/'+str(p.relative_to(build))if p.is_relative_to(build)else'controls/'+str(p).lstrip('/')
assert len(manifest['pins'])==3154 and all(inv[member(p)]['sha256']==h for p,h in manifest['pins'].items())
old=R/'rocq/AguaLArenaNameStringPromotionPreparation.v';raw(old,'a7debe5c5dd6c16bbbd344cb089bb72ce6bd52c17e6045a00dec6a70964f0f4e')
for p in (R/'rocq/AguaLArenaNameStringPromotionPreparation.v',build/'AguaLArenaNameStringPromotionPreparation.v'):assert inv[member(p)]['sha256']==checked[str(old)]
result=doc(build/'partial-extension-result.json');failed_inputs={};assert len(result['commands'])==118
for cmd in result['commands']:
 rec=doc(cmd['receipt'],cmd['receipt_sha256'])
 for p,h in rec['inputs'].items():assert inv[member(p)]['sha256']==h;failed_inputs[p]=h
assert len(failed_inputs)==956
archive=Path(manifest['archive']['path']);assert archive==D/'whole-failed-generation.tar.gz'
raw(archive,'5e44d5f4d1eeaa14181cc6585461eb986d7c61d19b8c96b182c11a3211194ca3');assert archive.stat().st_size==manifest['archive']['bytes']==49276239
assert receipt['outputs']=={str(D/n):checked[str(D/n)]for n in ('inventory-before.json','inventory-after.json','whole-failed-generation.tar.gz','archive-manifest.json')}
assert receipt['expected_outputs']==recipe['expected_output_paths'] and set(receipt['expected_outputs'])==set(receipt['outputs'])
expected_stdout={'manifest':str(D/'archive-manifest.json'),'manifest_sha256':checked[str(D/'archive-manifest.json')],'archive':{k:manifest['archive'][k]for k in ('path','sha256','bytes')},'members':13392}
assert raw(A/'command.log').decode()==json.dumps(expected_stdout)+'\n'
scan=pf['group_absence'];assert len(scan['groups'])==703 and len(pf['required_absent_pids'])==64 and not any(scan[k]for k in ('members','errors','disappeared'))
assert not set(pf['required_absent_pids'])&{x['pid']for x in scan['observations']}
chain=pf['launcher_observed_ancestry'];assert [x['pid']for x in chain]==[170838,170837,170836,170834,599]
for x,y in zip(chain,chain[1:]):assert x['ppid']==y['pid']
rows=chain[:-1]
for x in (manifest,receipt,out,col):assert x['proof_acceptance']is False and x['full_port_complete']is False
assert manifest['kernel_executed']is manifest['usable_as_origin']is out['usable_as_origin']is False
ret=O/'retained-attempt';ret.mkdir(exist_ok=False);copies={}
for p in sorted(A.iterdir()):
 b=raw(p);q=ret/p.name;q.open('xb').write(b);copies[str(p)]={'path':str(q),'sha256':checked[str(p)]}
raw(Path(__file__))
p=C/'persistent-string-promotion-generation7-preservation-root-actual-review-v1.json'
d={'schema':'promotion_generation7_preservation_root_actual_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_files':checked,'retained_attempt_files':copies,'actual_tool_session':87576,'actual_terminal_chunk':'9565ee','actual_terminal_exit_code':0,'full_actual_dispatch_start_all_polls_terminal_verified':True,'archive_digest_rechecked':True,'archive_independently_decoded_by_root':False,'complete_archive_readback_basis':'Exact reviewed workeredaed executed under linux_job; completed every member/content/metadata check, gzip CRC/EOF/tar padding and all three inventories. Root verified full actual terminal, receipt, raw resource evidence, complete inventories and separately rehashed archive. Root did not decode archive payload.','archive':manifest['archive'],'archive_manifest_sha256':checked[str(D/'archive-manifest.json')],'archive_member_count':13392,'complete_failed_receipt_956_input_coverage_verified':True,'actual_archive_runner_inputs_hashed':3218,'raw_resource_samples':len(samples),'sampled_peak_group_rss_bytes':max(rss),'minimum_observed_headroom_bytes':min(heads),'whole_failed_generation_preserved':True,'originals_unchanged_during_preservation':True,'source_repair_may_follow_after_independent_review':True,'new_worker_leader':receipt['leader'],'new_control_rows':rows,'required_next_history_groups':704,'required_next_control_count':68,'per_poll_local_recorded_utc_available':True,'per_poll_clock_chronology_claimed':True,'terminal_validation_variant':'strict timed validator specialized for schema, actual default-separator stdout, and exact every-token-single-quoted shell encoding with independent argv split equality; original actual returns unchanged','current_absence_observed_by_this_review':False,'failed_generation_usable_as_origin':False,'kernel_audit_performed':False,'proof_acceptance':False,'full_port_complete':False}
with p.open('x')as f:json.dump(d,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'root_actual_review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'archive_bytes':49276239,'members':13392,'resource_samples':len(samples),'new_controls':[x['pid']for x in rows],'full_port_complete':False}))
