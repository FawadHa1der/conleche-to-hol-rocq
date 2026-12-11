"""Resume finite independent metadata checks after workspace reconnection.

Re-executes the pinned readonly review prefix, then binds root and exact untimed
terminal evidence. Never invokes archive/proof workers, scans, or payload maps.
"""
import ast,datetime,hashlib,json,os,shlex,stat
from copy import deepcopy
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=Path(__file__).parent
A=E/'persistent-string-promotion-generation5-preservation-actual-v1';T=E/'persistent-string-promotion-generation5-preservation-actual-terminal-peer-v1'
checked={};checks=[]
def raw(p,h=None):
 p=Path(p);s=p.lstat();assert p.resolve(strict=True)==p and stat.S_ISREG(s.st_mode) and s.st_nlink==1
 with p.open('rb')as f:b=f.read()
 after=p.lstat();assert all(getattr(s,k)==getattr(after,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'))
 digest=hashlib.sha256(b).hexdigest();assert h is None or digest==h,(str(p),digest,h)
 assert str(p)not in checked or checked[str(p)]==digest;checked[str(p)]=digest;return b
def doc(p,h=None):return json.loads(raw(p,h))
def check(n,v):assert v,n;checks.append(n)
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
source=raw(H/'review-metadata.py','c8d774b57dc377421d56da779518222f5ad7bb5746ca8152d9cdc49bf51be383').decode()
delimiter="result={'schema':'persistent_string_promotion_generation5_independent_actual_details_v1'"
check('exact readonly original prefix split',source.count(delimiter)==1)
prefix=source.split(delimiter)[0]
ns={'__file__':str(H/'review-metadata.py'),'__name__':'resumed_readonly_metadata_review'}
exec(compile(prefix,str(H/'review-metadata.py')+'#readonly-prefix','exec',dont_inherit=True,optimize=0),ns)
check('all44 previous metadata checks rerun',len(ns['checks'])==44)
for p,h in ns['checked'].items():
 assert p not in checked or checked[p]==h;checked[p]=h
old=doc(H/'review-details.json','febb85c4ccd5f6125a29cb5e06ffbd46da8dd3ad57d95dfdc620b0425035a9fe')
check('old44 results and finite descriptor set unchanged',old['checks']==ns['checks']and old['checked_files']==ns['checked'])
terminal=doc(T/'review.json','96e2d106a5700046f946c4826dbe050f27ca1fd1afff995d6610c55826891050')
for p,h in terminal['checked_files'].items():raw(p,h)
for n,h in [('manifest.json','42eaa53e98cdc469f72ad8877daf732eeb247f3cadf2b90af259a0dd1f2462f3'),('freeze.json','5e18021904edd7d86fb2b4e70bb980bc370995535e2164f64946a8ad554e5932')]:doc(T/n,h)
check('existing24 terminal checks retained with absent-poll-time disclosure',terminal['checks_passed']==24 and terminal['actual_terminal_review_passed']is True and terminal['blocking_findings']==[] and terminal['individual_poll_utc_timestamps_present']is False and terminal['individual_poll_utc_chronology_claimed']is False)
root=doc(C/'persistent-string-promotion-generation5-preservation-root-actual-review-v1.json','18a9ef78f4c95c2309fe497183f7ad9913741c2ed3fa8c9ffe244917e9dc2996')
check('rootactual precise scope and successful actual anchors',root['issuer']=='root'and root['actual_tool_session']==64642 and root['actual_terminal_chunk']=='4282c6'and root['actual_terminal_exit_code']==0 and root['archive_digest_rechecked']is True and root['archive_independently_decoded_by_root']is False and root['whole_failed_generation_preserved']is True and root['originals_unchanged_during_preservation']is True)
check('rootactual matches independent archive resource and union observations',root['archive']==ns['report']['archive'] and root['archive_member_count']==13289 and root['raw_resource_samples']==120 and root['sampled_peak_group_rss_bytes']==ns['peak'] and root['minimum_observed_headroom_bytes']==ns['minimum'] and root['new_worker_leader']==ns['leader'] and root['new_control_rows']==ns['ancestry'][:-1] and root['required_next_history_groups']==467 and root['required_next_control_count']==42)
check('rootactual explicitly discloses missing poll times',root['per_poll_local_recorded_utc_available']is False and root['per_poll_clock_chronology_claimed']is False)
for original,copy in root['retained_attempt_files'].items():
 check('root retained actual job copy '+Path(original).name,ns['checked'][original]==copy['sha256']);raw(copy['path'],copy['sha256'])
failed=doc(A/'confirm-attempt01-tool-return.json','d11ca601069a0aded361dcf901be0569e743129d99874abcd54615426218e2c6')
check('original missing-timestamp refusal retained',failed['chunk_id']=='c840e4'and failed['exit_code']==1 and 'ValueError: poll fields' in failed['output'])
done=doc(A/'confirm-attempt02-tool-returns.json','0f047cb27d9f4b4ddd46f9e02849a6c9ae5853a5efed8f9c9ef94c37e7255eb3')
check('actual root review start and zero terminal collected',done['start']['chunk_id']=='f25dc0'and done['start']['session_id']==72022 and 'exit_code'not in done['start']and done['terminal']['chunk_id']=='ca8a64'and done['terminal']['exit_code']==0 and 'session_id'not in done['terminal'])
rootresult=json.loads(done['start']['output']);check('root actual stdout binds exact report',rootresult['sha256']==checked[str(C/'persistent-string-promotion-generation5-preservation-root-actual-review-v1.json')]and done['terminal']['output']=='')
raw(A/'confirm.py','f6c3cee91af59acb2f9bd41759f3e3983ba813c20858d4bf3ea5d9708b537d6e')
adapter=raw(A/'confirm-v2.py','3e774e9f0ff03328cb37e0002292ea3b8f7f57bff968b44f1e6e32aba5937254').decode()
postpath=E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py'
postsource=raw(postpath,'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3').decode()
pn={'__name__':'resumed_pure_terminal_review'};exec(compile(postsource,str(postpath),'exec'),pn)
fn=next(n for n in ast.parse(postsource).body if isinstance(n,ast.FunctionDef)and n.name=='validate_collection');text=ast.get_source_segment(postsource,fn)
for a,b in [('hol_remaining100_completed_audit_actual_tool_terminal_collection_v1','promotion_generation5_preservation_actual_tool_terminal_collection_v1'),("canon(outcome) + '\\n'","json.dumps(outcome,sort_keys=True,allow_nan=False) + '\\n'")]:
 check('one exact terminal adapter replacement '+a,text.count(a)==1);text=text.replace(a,b)
old_poll="""            require(set(call) == {'tool', 'arguments', 'tool_result', 'recorded_utc'}, 'poll fields')
            instant = utc(call['recorded_utc'])
            require(previous is None or previous <= instant, 'poll chronology')
            previous = instant"""
check('one exact missing-poll-time block',text.count(old_poll)==1)
text=text.replace(old_poll,"            require(set(call) == {'tool', 'arguments', 'tool_result'}, 'exact untimed64642 poll fields')")
exec(compile(text,'<reviewed exact64642 terminal adapter>','exec'),pn)
collection=ns['collection'];out=ns['out'];template=doc(E/'persistent-string-promotion-generation5-preservation-root-source-v1/command-template.json','543c9a437030a82c007e54e06e988daabde2d621a59e7d9ebd0507cf6a09e8c8');argv=list(template['argv']);assert argv[-1]is None;argv[-1]='49302f723a68e89f03e2b109e1a2deafab8894fd9dbed9a5437adac1632fb5c5'
check('exact64642 call-vector closed before adapter',collection['session_id']==64642 and [x['tool_result']['chunk_id']for x in [collection['start'],*collection['collections']]]==['6f4053','6456f6','4282c6'])
pn['validate_collection'](collection,argv,out);check('complete unchanged raw/session/argv/top-last/stdout/exit predicates passed',True)
check('available actual enclosing chronology',pn['utc'](out['started_utc'])<=pn['utc'](out['finished_utc'])<=pn['utc'](collection['recorded_utc']))
def validate_exact(c):
 assert c['session_id']==64642 and [x['tool_result']['chunk_id']for x in [c['start'],*c['collections']]]==['6f4053','6456f6','4282c6']
 assert pn['utc'](out['started_utc'])<=pn['utc'](out['finished_utc'])<=pn['utc'](c['recorded_utc'])
 pn['validate_collection'](c,argv,out)
mutations=[
 ('wrong session',lambda c:c.update(session_id=1)),
 ('lost first poll',lambda c:c['collections'].pop(0)),
 ('reordered polls',lambda c:c['collections'].reverse()),
 ('wrong chunk',lambda c:c['collections'][0]['tool_result'].update(chunk_id='wrong')),
 ('invented poll time',lambda c:c['collections'][0].update(recorded_utc='2026-12-11T01:14:10+00:00')),
 ('wrong dispatch',lambda c:c['start']['arguments'].update(cmd='true')),
 ('wrong cwd',lambda c:c['start']['arguments'].update(workdir='/tmp')),
 ('wrong start session',lambda c:c['start']['tool_result'].update(session_id=1)),
 ('wrong poll session',lambda c:c['collections'][0]['arguments'].update(session_id=1)),
 ('poll input bytes',lambda c:c['collections'][0]['arguments'].update(chars='x')),
 ('early exit',lambda c:c['collections'][0]['tool_result'].update(exit_code=0)),
 ('terminal nonzero',lambda c:c['collections'][-1]['tool_result'].update(exit_code=1)),
 ('terminal still running',lambda c:c['collections'][-1]['tool_result'].update(session_id=64642)),
 ('top result altered',lambda c:c['tool_result'].update(exit_code=1)),
 ('stdout altered',lambda c:c['collections'][-1]['tool_result'].update(output='{}\n')),
 ('unknown raw field',lambda c:c['collections'][0]['tool_result'].update(unexpected=True)),
 ('negative elapsed',lambda c:c['collections'][0]['tool_result'].update(wall_time_seconds=-1)),
 ('proof flag true',lambda c:c.update(proof_acceptance=True)),
 ('collection predates finish',lambda c:c.update(recorded_utc='2026-12-11T01:14:00+00:00'))]
validate_exact(collection)
for name,change in mutations:
 altered=deepcopy(collection);change(altered)
 try:validate_exact(altered)
 except (AssertionError,ValueError,KeyError):check('reject '+name,True)
 else:raise AssertionError('accepted '+name)
failed_collection=doc(E/'persistent-string-promotion-gate-materialization-root-launch-v5/guard-tool-terminal-collection.json','f5cdf9d3b81aa72f68b78e6682891853b1f1da1c7aefe2bced6b80d5df7b6a80')
check('exact preserved failed proof identity',failed_collection['session_id']==73700 and type(failed_collection['tool_result']['exit_code'])is int and failed_collection['tool_result']['exit_code']==1)
before=E/'pool-copy0-body-reduction-repair-source-v1/before/AguaLArenaPoolCopy0.v';raw(before,'31b28fa5d3ce18ed663188c376c601727b74afc568075b0997d8c0092a0dc280')
canonical=R/'rocq/AguaLArenaPoolCopy0.v'
check('old source provenance retained without live canonical read',str(canonical)not in checked and ns['inventory']['generation/AguaLArenaPoolCopy0.v']['sha256']==checked[str(before)] and ns['inventory']['controls/'+str(canonical).lstrip('/')]['sha256']==checked[str(before)])
check('all acceptance and runtime claims remain false',all(root[k]is False for k in ('current_absence_observed_by_this_review','failed_generation_usable_as_origin','kernel_audit_performed','proof_acceptance','full_port_complete')))
raw(Path(__file__))
result={'schema':'generation5_preservation_independent_actual_resume_review_v1','reviewer':'gen5_actual_peer_resume','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'review_passed':True,'blocking_findings':[],'checks':checks,'checks_passed':len(checks),'original44_metadata_checks_rerun':True,'original24_terminal_checks_inspected':True,'checked_files':checked,'archive_independently_rehashed':True,'archive_independently_decoded':False,'original_input_payload_map_dereferenced':False,'current_process_or_resource_scan_performed':False,'worker_or_proof_job_executed':False,'poll_wrapper_local_timestamps_available':False,'poll_clock_chronology_claimed':False,'scope':'Finite retained metadata, raw resource series, equal complete inventories and archive SHA. Exact64642 untimed wrappers preserve all raw call/session/argv/top-last/stdout/exit checks; only unavailable per-poll local timestamps are omitted. Original timestamp-validation refusal retained. Worker complete gzip/tar member decoding is supported by reviewed source and successful actual receipt, not an independent decode claim.','whole_generation_preserved':True,'originals_unchanged_during_worker_observations':True,'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'resume-review-details.json'
with p.open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'details':{'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()},'resume_checks':len(checks),'metadata_checks_rerun':44,'checked_files':len(checked),'archive_rehashed':True,'archive_decoded':False,'proof_acceptance':False,'full_port_complete':False}))
