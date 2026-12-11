"""Independent retained actual metadata review. No operational functions or payload traversal."""
import datetime,hashlib,json,math,shlex,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-v7-launch-actual-metadata-independent-v1'
BO=E/'persistent-string-promotion-final-boundary-review-root-launch-v8';B=E/'persistent-string-promotion-final-boundary-review-v8'
O=E/'persistent-string-promotion-gate-materialization-root-launch-v8';W=E/'persistent-string-promotion-gate-materialization-v8'
P=E/'persistent-string-promotion-gate-materialization-root-post-v8'
checked={};copies={};checks=[];sessions={}
def ck(value,label):
 assert value,label
 checks.append(label)
def canon(x):return json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False)
def utc(x):
 assert type(x)is str
 t=datetime.datetime.fromisoformat(x);assert t.utcoffset()==datetime.timedelta(0);return t
def metadata(p):
 p=Path(p);assert p.is_relative_to(C)and p.suffix in ('.json','.jsonl','.py','.md'),p
 return p
def hashfile(p):
 h=hashlib.sha256()
 with p.open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def pin(p,expected=None):
 p=metadata(p);before=p.stat()
 assert stat.S_ISREG(before.st_mode)and before.st_nlink==1
 limit=128*2**20 if p==B/'physical-capture.json'else 64*2**20
 assert 0<=before.st_size<=limit,(p,before.st_size,limit)
 d=hashfile(p);after=p.stat();assert (before.st_size,before.st_mtime_ns,before.st_ctime_ns)==(after.st_size,after.st_mtime_ns,after.st_ctime_ns)
 assert expected is None or d==expected,(p,d,expected)
 checked[str(p)]={'path':str(p),'root_relative_path':str(p.relative_to(R)),'sha256':d,'bytes':before.st_size,'handling':'rehashed_in_place'}
 return d
def raw(p,expected=None):
 p=metadata(p);pin(p,expected);return p.read_bytes()
def doc(p,expected=None):return json.loads(raw(p,expected))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]['sha256']}
def take(r):return doc(r['path'],r['sha256'])
def retain(p):
 p=metadata(p);pin(p);assert checked[str(p)]['bytes']<=2**20,'small accountability copy only'
 target=H/'retained'/p.relative_to(R);target.parent.mkdir(parents=True,exist_ok=True);b=p.read_bytes()
 assert hashlib.sha256(b).hexdigest()==checked[str(p)]['sha256']
 with target.open('xb')as f:f.write(b)
 assert hashfile(target)==checked[str(p)]['sha256']
 copies[str(p)]={'original':checked[str(p)],'retained':{'path':str(target),'root_relative_path':str(target.relative_to(R)),'sha256':checked[str(p)]['sha256'],'bytes':len(b)}}
def save(p,v):
 b=(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
def falseflags(x):
 assert x['proof_acceptance']is False and x['full_port_complete']is False
def full11(collection,argv,outcome,session,startpath,pollpaths,label):
 assert set(collection)==set('schema recorded_utc session_id tool arguments tool_result start collections direct_tool_terminal_collected proof_acceptance full_port_complete'.split())
 falseflags(collection);assert collection['direct_tool_terminal_collected']is True
 start=collection['start'];assert set(start)=={'tool','arguments','tool_result'}and start['tool']=='exec_command'
 a=start['arguments'];assert a['cmd']==shlex.join(argv)and a['workdir']==str(R)and a.get('tty',False)is False
 assert set(a)<=set('cmd workdir max_output_tokens yield_time_ms tty'.split())
 assert all(type(a[k])is int and a[k]>0 for k in ('max_output_tokens','yield_time_ms'))
 assert collection['session_id']==session and type(session)is int and session>0
 assert canon(start)==canon(doc(startpath))
 polls=collection['collections'];assert len(polls)==len(pollpaths)
 calls=[start,*polls];out='';previous=None
 for i,call in enumerate(calls):
  if i:
   assert canon(call)==canon(doc(pollpaths[i-1]))
   assert set(call)=={'tool','arguments','tool_result','recorded_utc'}and call['tool']=='write_stdin'
   a=call['arguments'];assert type(a['session_id'])is int and a['session_id']==session and a.get('chars','')==''
   assert set(a)<=set('session_id chars yield_time_ms max_output_tokens'.split())
   assert all(type(a[k])is int and a[k]>0 for k in ('yield_time_ms','max_output_tokens'))
   t=utc(call['recorded_utc']);assert previous is None or previous<=t;previous=t
  r=call['tool_result'];assert set(r)<=set('chunk_id wall_time_seconds exit_code original_token_count output session_id'.split())
  assert set('chunk_id wall_time_seconds original_token_count output'.split())<=set(r)
  assert type(r['chunk_id'])is str and r['chunk_id']and type(r['output'])is str
  assert type(r['wall_time_seconds'])in (int,float)and math.isfinite(r['wall_time_seconds'])and r['wall_time_seconds']>=0
  assert type(r['original_token_count'])is int and r['original_token_count']>=0
  out+=r['output']
  if i<len(calls)-1:assert type(r['session_id'])is int and r['session_id']==session and 'exit_code'not in r
  else:assert type(r['exit_code'])is int and r['exit_code']==0 and 'session_id'not in r
 assert all(canon(collection[k])==canon(calls[-1][k])for k in ('tool','arguments','tool_result'))
 assert previous is None or previous<=utc(collection['recorded_utc'])
 assert out==canon(outcome)+'\n'
 sessions[label]={'session_id':session,'terminal_exit_code':0,'chunks':[c['tool_result']['chunk_id']for c in calls],'call_count':len(calls)}
 ck(True,'exact full11 '+label+' start/all timed polls/stdout/primitive zero terminal')
ba_path=C/'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v8.json'
wa_path=C/'persistent-string-promotion-gate-materialization-root-actual-acceptance-v8.json'
ba=doc(ba_path,'c016ea1f87455e5addd069409a676fbaa190e7669012a577571b49c553b223f8')
wa=doc(wa_path,'c2ba45946ea4b7f192dff507e5608cc1e3adbca2562eea7f0cc8433135da5fcf')
bv=doc(BO/'terminal-verification.json','04c99a24f27915b4cb261b5d5a3bbe1167bcbc7eb214926d84d458b1ee535d25')
ck(len(bv['checked_files'])==18 and len(wa['checked_files'])==33,'bounded direct root metadata maps18+33')
for x in (bv,wa):
 for p,d in x['checked_files'].items():pin(p,d)
falseflags(ba);falseflags(wa);falseflags(bv)
ck(ba['issuer']=='root'and ba['actual_boundary_terminal_accepted']is True and ba['actual_tool_terminal_reviewed']is True,'boundary root actual acceptance')
cap=take(ba['capsule']);report=take(ba['independent_boundary_review']);bc=take(ba['tool_terminal_collection'])
bo=doc(B/'outcome.json');br=doc(B/'review-result.json');resources=doc(B/'resources.json')
ck(bo['capsule']==ba['capsule']and bo['files']['independent_review']==ba['independent_boundary_review'],'boundary outcome/capsule/report joins')
for r in bo['files'].values():pin(r['path'],r['sha256'])
pin(bo['source']['path'],bo['source']['sha256'])
pin(cap['source']['path'],cap['source']['sha256']);pin(cap['root_source_review']['path'],cap['root_source_review']['sha256'])
bcommand=doc(BO/'command-request.json');bt=doc(E/'persistent-string-promotion-final-boundary-review-source-v6/command-template.json')
bargv=list(bt['argv']);assert bargv[-1]is None;bargv[-1]=ba['capsule']['sha256']
ck(bcommand['root_capsule']==ba['capsule']and bcommand['arguments']==bc['start']['arguments'],'boundary exact capsule request/dispatch')
full11(bc,bargv,bo,56240,BO/'start.json',[BO/('poll-%03d.json'%i)for i in range(1,4)],'boundary')
ck(bc['schema']=='persistent_string_promotion_final_boundary_review_actual_tool_terminal_collection_v1','boundary collection schema')
ck(bo['status']=='complete_independent_boundary_review_passed_not_compiler_or_proof_acceptance'and bo['error']is None and bo['traceback']is None,'successful boundary status no proof claim')
ck(all(bo[k]is True for k in ('actual_preparation_and_scan_terminals_verified','full_production_prepare_replayed','two_complete_independent_reads')),'root boundary recorded successful replay flags')
ck(all(bo[k]is False for k in ('command_child_spawned','compiler_launch_authorized','gate_issued','proof_acceptance','full_port_complete')),'boundary no child/compiler/gate/proof authority')
ck(report['checked_files']=={**cap['input_refs'],ba['capsule']['path']:ba['capsule']['sha256']}and len(report['checked_files'])==13576,'exact boundary finite map adds capsule only; entries not dereferenced')
ck(report['actual_boundary_review_passed']is True and report['blocking_findings']==[],'boundary independent completed report')
ck(bv['input_count']==br['complete_checked_file_count']==13576 and bv['input_bytes_per_pass']==br['complete_checked_bytes']==1997588551,'boundary counts and byte census agree')
ck(len(br['leaders'])==585 and len(br['required_absent_pids'])==59 and len(br['post_disposition_sessions'])==10,'boundary585/59 and10positive sessions')
capture=take(bo['files']['physical_capture']);cpins=capture['input_refs'];leaves=capture['leaf_identities'];parents=capture['parent_identities']
ck(cpins==report['checked_files']and len(cpins)==capture['file_count']==13576,'captured finite map exact')
ck(capture['total_bytes']==1997588551==sum(x['size']for x in leaves.values()),'capture recorded byte total')
ck(all(capture[k]is True for k in ('physical_canonical_identity_observed','two_complete_independently_opened_reads','second_read_bytes_equal_retained_first_read')),'recorded complete capture assertions')
ck(capture['archive_decoded']is False and capture['compiler_launch_authorized']is False,'capture no archive decode/compiler')
for phase in ('first_reads','second_reads'):
 rows=capture[phase];assert set(rows)==set(cpins)==set(leaves)
 for p,d in cpins.items():
  v=rows[p];ident=leaves[p]
  assert v['path']==p and v['expected_sha256']==v['observed_sha256']==d and v['bytes_observed']==ident['size']
  assert v['completed']is True and v['error']is None and v['cleanup_error']is None
  assert all(v[k]==ident for k in ('before_identity','opened_identity','after_fd_identity','after_identity'))
  assert v['parents_before']==v['parents_after']=={str(x):parents[str(x)]for x in Path(p).parents}
 ck(True,'all13576 '+phase+' retained digest/bytes/identity/ancestor observations agree')
closure=capture['final_identity_closure']
ck(closure['completed']is True and closure['error']is None and closure['leaf_count']==13576 and closure['leaf_identities']==leaves and closure['parent_identities']==parents and closure['parent_count']==len(parents)==1226,'complete retained final leaf/parent identity closure')
physicalbytes=checked[bo['files']['physical_capture']['path']]['bytes'];del capture,leaves,parents,rows
wc=take(wa['collection']);wo=take(wa['outcome']);request=take(wa['root_request'])
wt=doc(E/'persistent-string-promotion-gate-materialization-source-v5/command-template.json');wargv=list(wt['argv']);assert wargv[-1]is None;wargv[-1]=wa['root_request']['sha256']
wcommand=doc(O/'command-request.json')
ck(wcommand['root_request']==wa['root_request']and wcommand['arguments']==wc['start']['arguments'],'writer exact root request dispatch')
full11(wc,wargv,wo,34705,O/'start.json',[O/('poll-%03d.json'%i)for i in range(1,4)],'writer')
ck(wc['schema']=='persistent_string_promotion_gate_materialization_actual_tool_terminal_collection_v1','writer collection schema')
ck(request['boundary_root_acceptance']==ref(ba_path)and request['capsule']==ba['capsule']and request['independent_boundary_review']==ba['independent_boundary_review'],'writer request binds accepted boundary')
ck(wo['root_request']==wa['root_request']and wo['source_arguments']==[wt['argv'][5],wt['argv'][7],wa['root_request']['sha256']],'writer source/request arguments')
pin(wt['argv'][5],wt['argv'][6]);ck(wt['argv'][6]==wt['argv'][7]=='de5a060168f8a68851948289f20daa191035bfb0f0da35daae5a2301f67eae77','exact accepted writer source identity (not algorithm review)')
ck(all(wo[k]is True for k in ('full_production_prepare_returned','full_production_materialize_returned','gate_written','fixed_outputs_complete','root_terminal_attestations_bound')),'writer completed output assertions')
ck(all(wo[k]is False for k in ('actual_boundary_tool_terminal_independently_verified_by_writer','history_rewritten','actual_guard_invoked','compiler_launch_authorized','proof_acceptance','full_port_complete')),'writer success has no compiler/proof acceptance')
ck(all(wo[k]is None for k in ('error','traceback','failure_observation')),'writer terminal has no recorded errors')
for value in wo['files'].values():pin(value['path'],value['sha256'])
wpins=take(wo['files']['declared_input_refs']);checkedpins=take(wo['files']['checked_input_refs'])
ck(wpins==checkedpins=={**report['checked_files'],ba['independent_boundary_review']['path']:ba['independent_boundary_review']['sha256']}and len(wpins)==13577,'writer closed map adds boundary report; entries not dereferenced')
inventory=take(wo['files']['inventory'])
ck(set(inventory)==set(wpins),'writer complete inventory domain')
total=sum(v['identity']['size']for v in inventory.values())
ck(total==wa['input_bytes_per_pass']==wo['captured_input_bytes']==2000152517,'writer exact total byte census')
for key in ('captured_input_count','second_full_read_count','final_identity_check_count'):ck(wo[key]==wa['input_count']==13577,'writer count '+key)
journal_counts={}
for key in ('first-pass.jsonl','second-pass.jsonl'):
 path=Path(wo['files'][key]['path']);count=0
 with path.open('rb')as f:
  for line,(p,d)in zip(f,sorted(wpins.items()),strict=True):
   row=json.loads(line);v=inventory[p];assert line==(canon(row)+'\n').encode()
   assert row['path']==p and row['expected_sha256']==row['observed_sha256']==d and row['bytes_observed']==v['identity']['size']
   assert row['completed']is True and row['error']is None
   assert v=={'path':p,'expected_sha256':d,'identity':row['identity'],'ancestors':row['ancestors']}
   count+=1
 assert count==13577;journal_counts[key]=count
 ck(True,'all13577 '+key+' retained compact rows/digests/identities match inventory')
gate=take(wa['gate']);mat=take(wa['materialization_result']);issuance=take(wa['issuance']);history=take(wa['history'])
ck(gate['input_refs']==wpins and mat['gate']==gate and mat['gate_ref']==wa['gate'],'materialized full gate exact')
ck(mat['history']==history and mat['history_ref']==wa['history']and gate['post_disposition_history']==wa['history'],'unchanged accepted history bytes/reference')
ck(len(history['jobs'])==11 and [(i,len(j['receipt_refs']))for i,j in enumerate(history['jobs'])if j['session_id']is None]==[(3,1)],'elevenjob history and genuine null receipt preserved')
ck(gate['issued_utc']==issuance['issued_utc']==wa['gate_issued_utc'],'single unchanged gate issuance timestamp')
ck(gate['independent_boundary_review']==ba['independent_boundary_review']and gate['fresh_root_absence']==cap['final_absence'],'gate binds accepted boundary and prior absence')
postc=doc(O/'post-tool-terminal-collection.json','3137c378c28cb07bba71894d1f63773203c725628288a04e875da8a11bf835b3')
postt=doc(O/'post-command-template.json','6193ac29c3abfe9eb8fd57f1e614d993a2d8ce0d171bddc77b7bcde46d0f9178')
postargv=list(postt['argv']);assert postargv[-2:]==[None,None];postargv[-2:]=[wa['collection']['sha256'],wa['root_request']['sha256']]
postout={'root_actual_writer_acceptance':ref(wa_path),'guard_command_request':wa['guard_command_request'],'actual_guard_invoked':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
full11(postc,postargv,postout,18108,O/'post-start.json',[O/'post-poll-001.json'],'writer_post')
ck(postc['schema']=='persistent_string_promotion_gate_materialization_root_post_actual_tool_terminal_collection_v1','post collection schema')
ck(doc(O/'post-command-request.json')['arguments']==postc['start']['arguments'],'exact post source/request dispatch')
ck(wa['source']=={'path':postt['argv'][5],'sha256':postt['argv'][6]}and postt['argv'][6]==postt['argv'][7]=='33b6796d7771e5747cf3486bcc0d6de2deeac353d5d5525d1027e03c2b506cde','post exact reviewed source-buffer identity')
guardrequest=take(wa['guard_command_request']);guardtemplate=doc(E/'persistent-string-promotion-gate-materialization-source-v5/guard-command-template.json','c2f3f443a146087d39b34ee2dcc17a02c48c9fc30921effd36815870c885ed42')
gargv=list(guardtemplate['argv']);assert gargv[-1]is None;gargv[-1]=wa['gate']['sha256']
ck(guardrequest['cmd']==shlex.join(gargv)and guardrequest['workdir']==str(R),'post emitted exact guard request only; guard run outside scope')
ck(wa['issuer']=='root'and wa['actual_gate_materialization_accepted']is True and wa['actual_tool_session']==34705 and type(wa['actual_tool_terminal_exit_code'])is int and wa['actual_tool_terminal_exit_code']==0,'writer actual acceptance exact session/exit')
ck(all(wa[k]is False for k in ('independent_physical_payload_reread_performed','current_process_absence_observed','ordinary_proof_or_audit_command_job_created','actual_guard_invoked','compiler_launch_authorized','proof_acceptance','full_port_complete')),'post/root actual metadata scope excludes physical/current/proof authority')
ck(0<=(utc(wa['recorded_utc'])-utc(wa['gate_issued_utc'])).total_seconds()<=120,'retained root acceptance occurred inside unchanged120s gate freshness')
times=[bo['started_utc'],bo['finished_utc'],bc['recorded_utc'],ba['recorded_utc'],request['issued_utc'],wo['started_utc'],issuance['issued_utc'],wo['finished_utc'],wc['recorded_utc'],wa['recorded_utc'],postc['recorded_utc']]
ck(all(utc(a)<=utc(b)for a,b in zip(times,times[1:])),'recorded boundary→writer→post chronology')
# Preserve only small actual accountability metadata; large journals/inventories remain pinned in place.
small=[ba_path,wa_path,BO/'terminal-verification.json',BO/'acceptance-tool-return.json',BO/'issue-tool-return.json',BO/'command-request.json',BO/'start.json',BO/'tool-terminal-collection.json',*[BO/('poll-%03d.json'%i)for i in range(1,4)],B/'outcome.json',B/'review-result.json',B/'resources.json',O/'issue-tool-return.json',O/'parameter-binding.json',O/'resource-observation.json',O/'command-request.json',O/'start.json',O/'tool-terminal-collection.json',*[O/('poll-%03d.json'%i)for i in range(1,4)],O/'post-command-builder-tool-return.json',O/'post-command-request.json',O/'post-start.json',O/'post-poll-001.json',O/'post-tool-terminal-collection.json',W/'outcome.json',W/'issuance.json',W/'source-arguments.json',W/'metadata-capture.json',P/'guard-command-request.json',Path(wa['root_request']['path'])]
for p in small:retain(p)
ck(len(copies)==len(small),'all requested small accountability copies exact')
source_metadata_bytes=sum(v['bytes']for v in checked.values());retainedbytes=sum(v['retained']['bytes']for v in copies.values())
pin(Path(__file__))
record={'schema':'persistent_string_promotion_v7_launch_independent_actual_metadata_review_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'reviewer':'held_draft_independent','actual_metadata_review_passed':True,'blocking_findings':[],'boundary_acceptance':ref(ba_path),'writer_post_acceptance':ref(wa_path),'boundary_collection':ref(BO/'tool-terminal-collection.json'),'writer_collection':ref(O/'tool-terminal-collection.json'),'post_collection':ref(O/'post-tool-terminal-collection.json'),'checked_files':{p:v['sha256']for p,v in sorted(checked.items())},'rehashed_in_place':dict(sorted(checked.items())),'retained_copies':dict(sorted(copies.items())),'checked_metadata_source_file_count':len(checked),'checked_metadata_source_bytes_excluding_review_script':source_metadata_bytes,'retained_small_file_count':len(copies),'retained_small_bytes':retainedbytes,'check_count':len(checks),'checks':checks,'actual_sessions':sessions,'boundary_file_count':13576,'boundary_bytes_per_pass':1997588551,'boundary_physical_capture_metadata_bytes':physicalbytes,'boundary_retained_observations_checked_per_pass':13576,'boundary_recorded_parent_count':1226,'writer_file_count':13577,'writer_bytes_per_pass':2000152517,'writer_retained_journal_rows':journal_counts,'writer_inventory_metadata_bytes':checked[str(W/'input-inventory.json')]['bytes'],'writer_first_journal_metadata_bytes':checked[str(W/'first-pass.jsonl')]['bytes'],'writer_second_journal_metadata_bytes':checked[str(W/'second-pass.jsonl')]['bytes'],'ordinary_linux_job_receipts_for_these_direct_helpers':[],'scope':'Independent retained actual source/JSON/JSONL metadata accountability only. Exact boundary56240, writer34705 and post18108 tool returns, source/request/acceptance joins, recorded identities and completed pass journals were checked. Existing128MiB exception applies only to named boundary physical-capture metadata. All direct finite large metadata rehashed in place; only small actual terminal/request/outcome/acceptance records were copied. Declared native/proof/object input maps were never traversed. No fresh physical capture, process scan, source/issuer/writer/post runtime function or proof command executed. Writer algorithm was authored by this reviewer; this is not a fresh independent writer source review. Root-issued actual physical reads are recorded evidence, not independent physical re-observation here. Guard48634/proof execution is outside this packet; successful launch metadata does not imply proof acceptance.','source_algorithm_independently_reviewed_here':False,'physical_payload_reobserved':False,'process_scan_performed':False,'declared_payload_map_dereferenced':False,'operational_entrypoints_executed':False,'proof_acceptance':False,'full_port_complete':False,'execution_authorization':False}
rr=save(H/'review.json',record)
print(json.dumps({'review':rr,'checks':len(checks),'checked_files':len(checked),'retained_small_files':len(copies),'retained_small_bytes':retainedbytes,'actual_metadata_review_passed':True,'full_port_complete':False},sort_keys=True))

