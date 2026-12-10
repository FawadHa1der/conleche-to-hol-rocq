"""Finite authorized decoder readback; no archive parser, current-process/resource probe or child command."""
import ast,base64,datetime,hashlib,json,math,os,re,shlex,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
SOURCE=E/'hol-remaining100-success-portable-independent-actual-procedure-v1'
OUTPUT=E/'hol-remaining100-success-portable-independent-actual-v1'
ROOT_LAUNCH=E/'hol-remaining100-success-portable-root-launch-v2'
OUT=E/'hol-remaining100-success-portable-outer-v1';DEST=E/'hol-remaining100-success-portable-parts-v1'
JOB=Path('/workspace/.proof-native/hol-remaining100-success-portable-jobs-v1/20261210T193131-f8900a0be951401b86b5876538ddcc53')
PRESERVED=E/'hol-remaining100-success-preserved-v1';ARCHIVE=PRESERVED/'whole-successful-producer-and-auditor.tar.gz'
FIXED={
 str(ROOT_LAUNCH/'root-evidence-observation.json'):'7c2c34f3f1fbd526163e44a85a47fde811b02cc6944c9856e58ba2fe6c9c99c1',
 str(ROOT_LAUNCH/'tool-terminal-collection.json'):'4bd52bf413d2c8e82fd7e6dc911573c6ef8b67d9b963a500543d1ae731610348',
 str(C/'hol-remaining100-success-portable-outer-root-disposition-v2.json'):'b8de393a31123cba395a258f2e0fc2419388a0c7d51998698e41d010000e505a',
 str(JOB/'receipt.json'):'44dd063a918cc1e5935c83691cf2aff100ac5c40d34c3f5d51041d56856aafb9',
 str(DEST/'independent-verification.json'):'b35dfd0504a8f86d0b3282ed771ef7e7ae62f0d783b17dcc1883d3d0c36b63a3',
 str(DEST/'parts-manifest.json'):'e6319047e16c795e31e86c79cc17b5b8bbe233a7c618821f8a842b2e29b473ed',
 str(E/'hol-remaining100-success-portable-binding-v1/root-concrete-recipe.json'):'4993ae0aa073d6d6bd7898a3b00cbe7ea8099d5e1be04d85714fcf21eb487579',
 str(E/'hol-remaining100-success-portable-binding-v1/root-bindings.json'):'b83f0f363482a7423a969dee7c89481a78b3abd4cd28ac689f29fbfcb21df350',
 str(E/'hol-remaining100-success-portable-binding-v1/historical-history.json'):'8fbcb5d23b069dc80a00f091356fb7d25495164e008ed3362f63d521b8196835',
 str(E/'hol-remaining100-success-portable-outer-source-v2/launcher.py'):'cb31fb0263a0e8b24e2d5c65227a7de9fbbfea5a42636210b41889c73c829780',
 str(E/'hol-remaining100-success-portable-outer-source-v2/outer-command-template.json'):'7c648505dafa0c0af7b739eb85077069f4e5f73f6b4fd2e31aa402d0cc4ae72e',
 str(C/'hol-remaining100-success-portable-outer-independent-source-review-v2.json'):'91c51b57b455a61e2f5ba784e21018b1d50ddd3da3d44c8ee4693dc91e1c7ef5',
 str(E/'hol-remaining100-success-portable-source-v2/worker.py'):'7168d6004360732d37a0f91d2bc3fab5d7e97e53816bb30b88aef0118d5ecab2',
 str(E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py'):'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3',
 str(E/'guard-hol-remaining100-completed-audit-v3.py'):'78662532b88691c4624dbd4f79e421cf3078fb819d2d102100dd5e5a4738d902',
 str(SOURCE/'checks.py'):'e9385eb0bf4a78affab25a66154fa00efb2b27e0213104600275b94fbff8e84f',
}
MEMBERS={str(OUT):sorted('launch-start.json resources.json runner-start.json fresh-absence.json input-observations.json runner-combined-output.bin outer-outcome.json'.split()),
 str(JOB):sorted('command.log receipt.json admission.json request.json final-memory.json samples.jsonl'.split()),
 str(DEST):sorted(['independent-verification.json','parts-manifest.json']+[ARCHIVE.name+'.part-'+str(i).zfill(3) for i in range(3)])}
NAMED=set(FIXED)|{str(Path(p)/n) for p,ns in MEMBERS.items() for n in ns}|{str(ARCHIVE),str(PRESERVED/'archive-manifest.json'),str(PRESERVED/'inventory-before.json'),str(E/'hol-remaining100-success-portable-actual-tool-request-v2.json')}

def canonical(value):return json.dumps(value,sort_keys=True,separators=(',',':'),allow_nan=False)
def need(value,message):
 if not value:raise ValueError(message)
def strict(raw):
 def pairs(items):
  value={}
  for k,v in items:need(k not in value,'duplicate JSON key');value[k]=v
  return value
 def reject(v):raise ValueError('nonfinite JSON')
 def finite(v):
  f=float(v);need(math.isfinite(f),'nonfinite JSON float');return f
 return json.loads(raw,object_pairs_hook=pairs,parse_constant=reject,parse_float=finite)
def identity(s):return {k:getattr(s,'st_'+k) for k in ('dev','ino','mode','nlink','size','mtime_ns','ctime_ns')}
def select(raw,names,scope,constants=False):
 tree=ast.parse(raw);nodes=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in names or constants and isinstance(n,ast.Assign)]
 need({n.name for n in nodes if isinstance(n,ast.FunctionDef)}==set(names),'pure source closure')
 exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pinned-pure-functions>','exec'),scope)

def main():
 need(sys.flags.isolated and sys.dont_write_bytecode and sys.flags.optimize==0,'isolated unoptimized source invocation')
 need(len(sys.argv)==2 and sys.argv[1]=='authorized-session87689','explicit fixed authorization token')
 OUTPUT.mkdir(mode=0o700)
 rows={};buffers={};checks=[];started=datetime.datetime.now(datetime.timezone.utc).isoformat();status='failed';error=None;result={}
 expected=dict(FIXED)
 def stream(path):
  p=Path(path);need(str(p) in NAMED,'outside finite authorized file set')
  need(p.is_absolute() and p.resolve(strict=True)==p,'canonical file path')
  for parent in p.parents:need(parent.resolve(strict=True)==parent and stat.S_ISDIR(parent.lstat().st_mode),'real canonical ancestor')
  before=identity(p.lstat());need(stat.S_ISREG(before['mode']) and before['nlink']==1 and before['size']<=256*2**20,'bounded single-link regular leaf')
  h=hashlib.sha256();count=0
  with p.open('rb') as f:
   need(identity(os.fstat(f.fileno()))==before,'opened identity differs')
   while chunk:=f.read(2**20):h.update(chunk);count+=len(chunk);yield chunk
   need(identity(os.fstat(f.fileno()))==before,'opened identity changed')
  need(identity(p.lstat())==before and count==before['size'],'path identity changed')
  digest=h.hexdigest();need(str(p) not in expected or expected[str(p)]==digest,'pinned bytes differ '+str(p))
  observation={'before':before,'after':identity(p.lstat()),'bytes':count,'sha256':digest}
  need(str(p) not in rows or rows[str(p)]==observation,'captured leaf changed')
  rows[str(p)]=observation
 def read(path):
  p=Path(path);need(p.stat().st_size<=32*2**20,'bounded metadata only');b=b''.join(stream(p));buffers[str(p)]=b;return b
 def doc(path):return strict(buffers[str(path)])
 def ref(path):return {'path':str(path),'sha256':rows[str(path)]['sha256']}
 def check(name,value):need(value,name);checks.append(name)
 try:
  root_path=ROOT_LAUNCH/'root-evidence-observation.json';read(root_path);root=doc(root_path)
  check('root observation no acceptance',root['issuer']=='root' and root['actual_tool_session']==87689 and type(root['actual_tool_exit_code']) is int and root['actual_tool_exit_code']==0 and root['proof_acceptance'] is root['full_port_complete'] is False)
  check('root finite capture assertions',root['all_inputs_reread_unchanged'] is root['complete_start_poll_terminal_checked'] is True and len(root['checked_files'])==45 and root['directory_membership']==MEMBERS)
  for p,d in root['checked_files'].items():
   if p in NAMED:need(p not in expected or expected[p]==d,'root/source pin disagreement');expected[p]=d
  for p in sorted(NAMED):
   if p!=str(ARCHIVE) and '.part-' not in Path(p).name and p!=str(root_path):read(p)
  for p,names in MEMBERS.items():check('exact finite directory '+p,sorted(x.name for x in Path(p).iterdir())==names)
  pure={};exec(compile(buffers[str(SOURCE/'checks.py')],'<frozen-pure-review-checks>','exec'),pure);same=pure['same'];utc=pure['utc']
  worker=E/'hol-remaining100-success-portable-source-v2/worker.py'
  wn={'Path':Path,'re':re,'math':math,'json':json,'datetime':datetime}
  select(buffers[str(worker)],{'need','same','positive','require','integer','leader','parse_fresh_proc_stat','validate_control_identity'},wn)
  worker_tree=ast.parse(buffers[str(worker)]);worker_constants={n.targets[0].id:ast.literal_eval(n.value) for n in worker_tree.body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id in ('SOURCE_PINS','EXTERNAL')}
  outer=E/'hol-remaining100-success-portable-outer-source-v2/launcher.py';on={'Path':Path,'re':re}
  select(buffers[str(outer)],{'require','validate_disposition'},on,True)
  guard=E/'guard-hol-remaining100-completed-audit-v3.py';gn={'Path':Path,'re':re,'datetime':datetime}
  select(buffers[str(guard)],{'require','integer','leader','identity_key','parse_observation'},gn)
  recipe_path=E/'hol-remaining100-success-portable-binding-v1/root-concrete-recipe.json';recipe=doc(recipe_path)
  binding_path=E/'hol-remaining100-success-portable-binding-v1/root-bindings.json';binding=doc(binding_path)
  history=doc(E/'hol-remaining100-success-portable-binding-v1/historical-history.json')
  outcome=doc(OUT/'outer-outcome.json');launch=doc(OUT/'launch-start.json');runner=doc(OUT/'runner-start.json');receipt=doc(JOB/'receipt.json')
  collection=doc(ROOT_LAUNCH/'tool-terminal-collection.json');request=doc(E/'hol-remaining100-success-portable-actual-tool-request-v2.json')
  disposition_path=C/'hol-remaining100-success-portable-outer-root-disposition-v2.json';disposition=doc(disposition_path)
  argv=doc(E/'hol-remaining100-success-portable-outer-source-v2/outer-command-template.json')['argv'];argv[-1]=ref(disposition_path)['sha256']
  check('exact frozen V2 actual command',len(argv)==9 and request['cmd']==shlex.join(argv) and collection['start']['arguments']==request)
  pn={'json':json,'math':math,'re':re,'datetime':datetime,'shlex':shlex,'ROOT':str(R)}
  select(buffers[str(E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py')],{'require','canon','same','strict_json','integer','utc','no_acceptance','validate_collection'},pn)
  check('decoder collection schema',collection['schema']=='hol_remaining100_success_portable_actual_tool_terminal_collection_v1')
  pn['validate_collection']({**collection,'schema':'hol_remaining100_completed_audit_actual_tool_terminal_collection_v1'},argv,outcome)
  check('exact actual session and sole terminal poll',collection['session_id']==87689 and len(collection['collections'])==1 and collection['start']['tool_result']['chunk_id']=='4badea' and collection['tool_result']['chunk_id']=='10da78')
  check('canonical exact persisted outcome',buffers[str(OUT/'outer-outcome.json')]==(canonical(outcome)+'\n').encode())
  outcome_keys=set('schema started_utc finished_utc launcher_pid runner_exit_code outer_exit_code source root_disposition recipe error receipt_refs all_command_receipts_listed unrecorded_child_group_identity runner_combined_output direct_tool_terminal_collected root_terminal_verification proof_acceptance full_port_complete launcher_identity control_pids runner_pid runner_identity later_history_role scope compiler_launch_authorized'.split())
  check('closed successful outcome',set(outcome)==outcome_keys and len(outcome_keys)==25 and outcome['scope']=='independent byte-level archive decoding and portable split; no compiler or mathematical acceptance')
  check('closed source launch record',set(launch)==set('schema started_utc recorded_utc launcher_pid launcher_identity source root_disposition recipe command_argv cwd proof_acceptance full_port_complete'.split()) and launch['schema']=='hol_remaining100_success_portable_outer_launch_start_v1')
  check('closed runner start record',set(runner)==set('schema dispatch_started_utc recorded_utc launcher_pid runner_pid runner_identity proof_acceptance full_port_complete'.split()) and runner['schema']=='hol_remaining100_success_portable_runner_start_v1')
  check('successful decoder envelope',outcome['schema']=='hol_remaining100_success_portable_outer_outcome_v1' and type(outcome['outer_exit_code']) is type(outcome['runner_exit_code']) is int and outcome['outer_exit_code']==outcome['runner_exit_code']==0 and outcome['error'] is None)
  check('complete one receipt',same(outcome['receipt_refs'],[ref(JOB/'receipt.json')]) and outcome['all_command_receipts_listed'] is True and outcome['unrecorded_child_group_identity'] is False)
  check('outer scope preserved',outcome['direct_tool_terminal_collected'] is False and outcome['root_terminal_verification'] is None and outcome['compiler_launch_authorized'] is outcome['proof_acceptance'] is outcome['full_port_complete'] is False and outcome['later_history_role']=='ordinary_proof_or_audit')
  for key,want in [('source',ref(outer)),('root_disposition',ref(disposition_path)),('recipe',ref(recipe_path))]:
   check('launch/outcome descriptor '+key,same(outcome[key],want) and same(launch[key],want))
  check('launch command and cwd',same(launch['command_argv'],recipe['runner_command_argv']) and launch['cwd']==str(R) and launch['started_utc']==outcome['started_utc'])
  launcher=wn['positive'](outcome['launcher_pid']);runner_pid=wn['positive'](outcome['runner_pid']);wn['validate_control_identity'](outcome['launcher_identity'],launcher);wn['validate_control_identity'](outcome['runner_identity'],runner_pid,launcher)
  check('complete distinct controls',launcher!=runner_pid and same(outcome['control_pids'],[launcher,runner_pid]) and launch['launcher_pid']==runner['launcher_pid']==launcher and runner['runner_pid']==runner_pid)
  check('exact start identities',same(launch['launcher_identity'],outcome['launcher_identity']) and same(runner['runner_identity'],outcome['runner_identity']))
  wn['leader'](receipt['leader']);check('receipt parent equals runner',receipt['leader']['ppid']==runner_pid)
  transcript=buffers[str(OUT/'runner-combined-output.bin')];envelope=outcome['runner_combined_output']
  check('exact transcript envelope',set(envelope)=={'path','exists','byte_count','sha256','encoding','data'} and envelope['path']==str(OUT/'runner-combined-output.bin') and envelope['exists'] is True and type(envelope['byte_count']) is int and envelope['byte_count']==len(transcript) and envelope['sha256']==ref(OUT/'runner-combined-output.bin')['sha256'] and envelope['encoding']=='base64' and base64.b64decode(envelope['data'],validate=True)==transcript and base64.b64encode(transcript).decode()==envelope['data'])
  check('exact runner terminal',same(strict(transcript),{'attempt':str(JOB),'status':'command_passed_not_proof_accepted','failure':None}))
  check('complete receipt command inputs and outputs',same(receipt['command'],recipe['worker_command_argv']) and same(receipt['inputs'],recipe['exact_input_sha256']) and len(receipt['inputs'])==20 and same(receipt['expected_outputs'],recipe['expected_output_paths']) and len(receipt['outputs'])==5 and set(receipt['outputs'])==set(recipe['expected_output_paths']))
  check('receipt runner origin',receipt['runner_sha256']==recipe['runner']['sha256'] and receipt['cwd']==str(R) and receipt['scope']=='command execution evidence only' and same(receipt['executable'],recipe['python']))
  evidence_names={'request.json','admission.json','command.log','samples.jsonl','final-memory.json'}
  check('exact five receipt evidence files',set(receipt['evidence_files'])==evidence_names)
  for name,d in receipt['evidence_files'].items():check('receipt evidence hash '+name,rows[str(JOB/name)]['sha256']==d)
  samples=[strict(line) for line in buffers[str(JOB/'samples.jsonl')].splitlines()]
  metrics=pure['validate_resources'](receipt,doc(JOB/'request.json'),doc(JOB/'admission.json'),samples,doc(JOB/'final-memory.json'))
  check('sample count matches independently captured root',metrics['sample_count']==root['raw_resource_sample_count']==53)
  h={'timestamp':utc,'strict_json':strict,'file_bytes':lambda p,d:buffers[str(p)] if rows[str(p)]['sha256']==d else (_ for _ in ()).throw(ValueError('peer pin'))}
  on['validate_disposition'](disposition,ref(outer)['sha256'],h,utc(launch['started_utc']))
  on['validate_disposition'](disposition,ref(outer)['sha256'],h,utc(runner['dispatch_started_utc']))
  scan=doc(OUT/'fresh-absence.json');observations=doc(OUT/'input-observations.json');resources=doc(OUT/'resources.json')
  check('closed fresh scan and resource records',set(scan)==set('schema started_utc finished_utc groups observations members errors disappeared leaders all_known_launcher_pids proof_acceptance full_port_complete'.split()) and set(resources)==set('recorded_utc memory disk_free_bytes minimum_headroom_bytes minimum_free_disk_bytes proof_acceptance full_port_complete'.split()))
  check('exact preflight input census',set(observations)==set(recipe['exact_input_sha256']) and all(r['path']==p and r['kind']=='file' and r['sha256']==recipe['exact_input_sha256'][p] for p,r in observations.items()))
  check('historical record remains non-live',len(history)==14 and history['actual_live_absence_claimed'] is False and history['all_jobs_since_prior_absence_listed'] is True)
  check('fresh scan complete23518history',scan['schema']=='hol_remaining100_success_portable_fresh_absence_v1' and same(scan['leaders'],history['leaders']) and len(scan['leaders'])==235 and same(scan['all_known_launcher_pids'],history['all_known_control_pids']) and len(scan['all_known_launcher_pids'])==18)
  for l in scan['leaders']:wn['leader'](l)
  check('fresh scan exact groups and completeness',same(scan['groups'],sorted(l['pgrp'] for l in scan['leaders'])) and all(scan[k]==[] for k in ('errors','members','disappeared')))
  scan_rows=[gn['parse_observation'](r) for r in scan['observations']]
  check('fresh scan raw observations exclude whole history',bool(scan_rows) and len({r['pid'] for r in scan_rows})==len(scan_rows) and all(r['pgrp'] not in scan['groups'] and r['pid'] not in scan['all_known_launcher_pids'] for r in scan_rows))
  head,_=pure['memory'](resources['memory'])
  check('outer resource admission',type(resources['disk_free_bytes']) is int and resources['disk_free_bytes']>=4*2**30 and head>=9*2**30 and resources['minimum_headroom_bytes']==9*2**30 and resources['minimum_free_disk_bytes']==4*2**30)
  check('retained launch and resource chronology',utc(history['recorded_utc'])<=utc(launch['started_utc'])<=utc(launch['recorded_utc'])<=utc(scan['started_utc'])<=utc(scan['finished_utc'])<=utc(resources['memory']['utc'])<=utc(resources['recorded_utc'])<=utc(runner['dispatch_started_utc'])<=utc(runner['recorded_utc'])<=utc(receipt['finished_utc'])<=utc(outcome['finished_utc'])<=utc(collection['recorded_utc']))
  check('receipt begins after dispatch',utc(runner['dispatch_started_utc'])<=utc(receipt['started_utc'])<=utc(receipt['finished_utc']))
  for value in (launch,runner,scan,resources):check('retained false scope '+str(len(checks)),value['proof_acceptance'] is value['full_port_complete'] is False)
  verification=doc(DEST/'independent-verification.json');manifest=doc(DEST/'parts-manifest.json');producer=doc(PRESERVED/'archive-manifest.json');inventory=doc(PRESERVED/'inventory-before.json')
  vkeys=set('schema recorded_utc binding archive_before archive_after retained_metadata_and_source_pins producer_receipt producer_tool_collection tar gzip_inflated_bytes terminal_zero_padding_bytes single_gzip_crc_size_eof_and_no_trailing_member every_tar_member_kind_metadata_and_payload_verified original_archive_unchanged original_member_paths_opened archive_extracted original42729_terminal_still_lost original_tool_terminal_collected original_parent_exit_reobserved accepted_HOL_replay_units_unchanged external_legacy_payloads standalone_full_prior_evidence_closure kernel_executed compiler_launch_authorized usable_as_origin proof_acceptance full_port_complete'.split())
  mkeys=set('schema archive_name original_archive binding producer_manifest producer_receipt producer_tool_collection parts concatenation part_target_bytes part_ceiling_bytes verification reconstruction original_archive_unchanged external_legacy_payloads standalone_full_prior_evidence_closure original42729_terminal_still_lost original_tool_terminal_collected original_parent_exit_reobserved kernel_executed compiler_launch_authorized usable_as_origin proof_acceptance full_port_complete'.split())
  check('closed verification and manifest',set(verification)==vkeys and len(vkeys)==27 and set(manifest)==mkeys and len(mkeys)==24 and verification['schema']=='hol_remaining100_success_portable_independent_archive_verification_v1' and manifest['schema']=='hol_remaining100_success_portable_parts_manifest_v1')
  check('producer metadata pins',ref(PRESERVED/'archive-manifest.json')==binding['producer_manifest'] and ref(PRESERVED/'inventory-before.json')==binding['inventory_before'])
  for value in (manifest,verification):
   check('output binding '+str(len(checks)),same(value['binding'],ref(binding_path)) and same(value['producer_receipt'],binding['producer_receipt']) and same(value['producer_tool_collection'],binding['tool_collection']) and same(value['external_legacy_payloads'],worker_constants['EXTERNAL']))
   for key in ('original_tool_terminal_collected','original_parent_exit_reobserved','standalone_full_prior_evidence_closure','kernel_executed','compiler_launch_authorized','usable_as_origin','proof_acceptance','full_port_complete'):check('false output '+key+str(len(checks)),value[key] is False)
   check('unchanged lost terminal scope '+str(len(checks)),value['original42729_terminal_still_lost'] is value['original_archive_unchanged'] is True)
  check('parser claims and unmodified math',verification['single_gzip_crc_size_eof_and_no_trailing_member'] is verification['every_tar_member_kind_metadata_and_payload_verified'] is True and verification['original_member_paths_opened'] is verification['archive_extracted'] is False and type(verification['accepted_HOL_replay_units_unchanged']) is int and verification['accepted_HOL_replay_units_unchanged']==342)
  retained={**worker_constants['SOURCE_PINS'],str(binding_path):ref(binding_path)['sha256'],binding['archive']['path']:binding['archive']['sha256']}
  for key in ('producer_manifest','inventory_before','inventory_after','outer_outcome','outer_transcript','tool_collection','root_observation','root_activation','producer_receipt'):retained[binding[key]['path']]=binding[key]['sha256']
  check('all decoder retained source metadata pins',same(verification['retained_metadata_and_source_pins'],retained))
  check('unchanged archive row and preflight observation',same(verification['archive_before'],verification['archive_after']) and same(verification['archive_before'],observations[str(ARCHIVE)]))
  tar=verification['tar'];file_bytes=sum(r['size'] for r in inventory.values() if r['kind']=='file')
  check('exact decoded inventory census',set(tar)=={'members','file_bytes','last_payload_end'} and type(tar['members']) is type(tar['file_bytes']) is type(tar['last_payload_end']) is int and tar['members']==len(inventory)==1645 and tar['file_bytes']==file_bytes==642351669 and tar['last_payload_end']%512==0)
  inflated=verification['gzip_inflated_bytes'];padding=verification['terminal_zero_padding_bytes']
  check('complete decoded padding census',type(inflated) is type(padding) is int and inflated%10240==0 and inflated-tar['last_payload_end']==padding==producer['tar_end_zero_padding_bytes'] and 1024<=padding<=11264)
  check('manifest linkage and policy',manifest['archive_name']==ARCHIVE.name and same(manifest['original_archive'],binding['archive']) and same(manifest['producer_manifest'],binding['producer_manifest']) and manifest['verification']=={'name':'independent-verification.json','sha256':ref(DEST/'independent-verification.json')['sha256']} and type(manifest['part_target_bytes']) is type(manifest['part_ceiling_bytes']) is int and manifest['part_target_bytes']==48*2**20 and manifest['part_ceiling_bytes']==50*2**20)
  check('exact reconstruction instructions',manifest['reconstruction']=='Concatenate exactly the listed part names in index order; verify the full byte count and SHA256 before use.')
  check('exact split sizes',len(manifest['parts'])==3 and [r['bytes'] for r in manifest['parts']]==recipe['expected_part_sizes']==[50331648,50331648,49558822])
  part_refs=[]
  for i,r in enumerate(manifest['parts']):
   check('closed ordered part '+str(i),set(r)=={'index','name','bytes','sha256'} and type(r['index']) is int and r['index']==i and r['name']==ARCHIVE.name+'.part-'+str(i).zfill(3))
   p=DEST/r['name'];expected[str(p)]=r['sha256'];part_refs.append({'index':i,'bytes':r['bytes'],'sha256':r['sha256']})
  expected[str(ARCHIVE)]=binding['archive']['sha256']
  byte_result=pure['verify_streams'](stream(ARCHIVE),[stream(DEST/r['name']) for r in manifest['parts']],{k:binding['archive'][k] for k in ('bytes','sha256')},part_refs)
  check('manifest ordered reconstruction',same(byte_result['concatenation'],manifest['concatenation']) and byte_result['whole']['bytes']==150222118)
  check('actual whole matches decoder identity',all(verification['archive_before'][k]==v for k,v in rows[str(ARCHIVE)]['before'].items()) and verification['archive_before']['sha256']==byte_result['whole']['sha256'])
  for path,d in receipt['outputs'].items():check('actual output digest '+path,rows[path]['sha256']==d)
  check('worker complete terminal',same(strict(buffers[str(JOB/'command.log')]),{'manifest':str(DEST/'parts-manifest.json'),'manifest_sha256':ref(DEST/'parts-manifest.json')['sha256'],'parts':3,'archive_sha256':binding['archive']['sha256'],'proof_acceptance':False,'full_port_complete':False}))
  check('verification within successful receipt',utc(receipt['started_utc'])<=utc(verification['recorded_utc'])<=utc(receipt['finished_utc']))
  for p in list(buffers):read(p)
  for p,names in MEMBERS.items():check('final unchanged membership '+p,sorted(x.name for x in Path(p).iterdir())==names)
  leaders=history['leaders']+[receipt['leader']];controls=sorted(set(history['all_known_control_pids'])|{launcher,runner_pid})
  check('new historical identities complete',len({(r['pid'],r['pgrp'],r['start_ticks']) for r in leaders})==len(leaders) and len(controls)==20)
  result={'resource_metrics':metrics,'raw_byte_reconstruction':byte_result,'receipt':ref(JOB/'receipt.json'),'tool_collection':ref(ROOT_LAUNCH/'tool-terminal-collection.json'),
   'root_observation':ref(root_path),'leader':receipt['leader'],'control_pids':[launcher,runner_pid],'launcher_identity':outcome['launcher_identity'],'runner_identity':outcome['runner_identity'],
   'later_historical_leaders':sorted(leaders,key=lambda r:(r['pid'],r['pgrp'],r['start_ticks'])),'later_known_controls':controls,
   'historical_union_is_live_absence':False,'all_named_metadata_reread_unchanged':True,'actual_whole_and_parts_streamed':True,
   'all45root_inputs_reread_by_peer':False,'original_payloads_or_current_toolchain_read':False}
  status='passed'
 except BaseException as exc:error={'type':type(exc).__name__,'message':str(exc)}
 report={'schema':'hol_remaining100_success_portable_independent_actual_review_v1','status':status,'actual_review_passed':status=='passed','blocking_findings':[] if error is None else [error],
  'started_utc':started,'finished_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source':str(Path(__file__)),
  'checks':checks,'check_count':len(checks),'file_observations':rows,'directory_membership':MEMBERS,'result':result,
  'archive_parser_executed':False,'current_process_resource_or_lock_operation':False,'compiler_kernel_or_other_job_executed':False,
  'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
 target=OUTPUT/'review.json'
 with target.open('x') as f:json.dump(report,f,sort_keys=True,indent=2);f.write('\n')
 print(canonical({'review':str(target),'sha256':hashlib.sha256(target.read_bytes()).hexdigest(),'status':status,'error':error,'checks':len(checks),'captured_files':len(rows),'proof_acceptance':False,'full_port_complete':False}))
 return 0 if status=='passed' else 1

if __name__=='__main__':raise SystemExit(main())
