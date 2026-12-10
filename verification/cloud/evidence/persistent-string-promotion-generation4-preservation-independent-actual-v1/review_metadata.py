"""Independent retained-actual METADATA review. Archive bytes and live canonical proof source are forbidden reads."""
import ast,datetime,hashlib,json,math,re,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=Path(__file__).parent;O=E/'persistent-string-promotion-generation4-preservation-actual-v2';D=E/'persistent-string-promotion-failure-v4';A=E/'persistent-string-promotion-generation4-preservation-source-v2'
J=Path('/workspace/.proof-native/persistent-string-promotion-generation4-preservation-jobs-v2/20261210T230323-06900059f6ca4b0d9f68c2bada1ae9b5');BUILD=Path('/workspace/.proof-native/linux-persistent-string-promotion-v4');CANONICAL=R/'rocq/AguaLArenaPoolCopy0Loop.v';BEFORE=E/'pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v';ARCHIVE=D/'whole-failed-generation.tar.gz'
checked={};checks=[];bytes_read=0
def need(v,m):
    if not v:raise ValueError(m)
def check(m,v):need(v,m);checks.append(m)
def sha(b):return hashlib.sha256(b).hexdigest()
def ref(p,h):return {'path':str(p),'sha256':h}
def raw(p,h):
    global bytes_read
    p=Path(p);need(p!=ARCHIVE and p!=CANONICAL and not p.is_relative_to(BUILD),'forbidden archive/live canonical/build payload read')
    need(p.is_relative_to(C)or p.is_relative_to(J),'finite source/retained metadata domain')
    s=p.lstat();need(stat.S_ISREG(s.st_mode)and s.st_nlink==1 and p.resolve(strict=True)==p and 0<=s.st_size<=64*2**20,'bounded canonical metadata leaf')
    b=p.read_bytes();need(sha(b)==h and p.lstat()==s,'metadata hash/identity changed');need(str(p)not in checked or checked[str(p)]==h,'conflicting pin');checked[str(p)]=h;bytes_read+=len(b);return b
def strict(b):
    def pairs(items):
        d={}
        for k,v in items:need(k not in d,'duplicate JSON key');d[k]=v
        return d
    def reject(v):raise ValueError('nonfinite JSON')
    def floating(v):
        f=float(v);need(math.isfinite(f),'finite JSON float');return f
    return json.loads(b.decode(),object_pairs_hook=pairs,parse_constant=reject,parse_float=floating)
def doc(p,h):return strict(raw(p,h))
def same(a,b):return json.dumps(a,sort_keys=True,separators=(',',':'),allow_nan=False)==json.dumps(b,sort_keys=True,separators=(',',':'),allow_nan=False)
def utc(v):
    need(type(v)is str,'UTC text');d=datetime.datetime.fromisoformat(v);need(d.utcoffset()==datetime.timedelta(0),'UTC offset');return d
def integer(v,minimum=0):need(type(v)is int and v>=minimum,'primitive integer');return v
def false(v):need(v['proof_acceptance']is False and v['full_port_complete']is False,'no proof/full acceptance')
def exact(v,names):need(type(v)is dict and set(v)==set(names.split()if type(names)is str else names),'exact fields')
def digest(v):need(type(v)is str and re.fullmatch('[0-9a-f]{64}',v),'SHA256');return v
sources={
 'worker':(A/'worker.py','08c99863cd63ea8039f6e55cb6ae6a8022cbf4ac1996804869d6872de5037d89'),
 'recipe':(A/'launch-recipe.json','6f94128892e8c996e822b0db07c5895427545efd2a01e480d36ce9f78c28e4dd'),
 'history':(A/'admission-history.json','4a30702f95dda1e7647a9d2942d6c76e0929981df0e1922b33ca0ba94494409a'),
 'launcher':(E/'persistent-string-promotion-generation4-preservation-root-source-v3/launch.py','ba2918b90e62f005d1d308470dfb178a32b76b49c274ac04c195fbfec6635939'),
 'root_source':(C/'persistent-string-promotion-generation4-preservation-root-source-review-v2.json','67d4c84b6e8ae3c197cf4621c175e8f3801aad53b257e1ba706e227d5de856f3'),
 'source_peer':(C/'persistent-string-promotion-generation4-preservation-independent-source-review-v2.json','d1bb6aec8f0b56deb3b13ff6bc3fdcc125d768df2fd14453b6dc6c530f815b59'),
 'runner':(C/'linux_job.py','d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'),
 'post':(E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py','35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3'),
 'scan_source':(E/'launch-persistent-string-promotion-actual-v9.py','c56b5ef1ceab031936659f1c95c5d086150a3127f5d7303032e373a3fcfa9a6f')}
source_bytes={k:raw(*v)for k,v in sources.items()};recipe=strict(source_bytes['recipe']);history=strict(source_bytes['history']);root_source=strict(source_bytes['root_source']);peer=strict(source_bytes['source_peer'])
check('root and independent source clearance',root_source['issuer']=='root'and root_source['source_review_passed']is True and root_source['actual_preservation_authorized_after_fresh_serial_admission']is True and peer['source_review_passed']is True and peer['blocking_findings']==[]);false(root_source);false(peer)
for k in ('worker','launcher'):check('root exact source pin '+k,root_source['checked_files'].get(str(sources[k][0]))==sources[k][1])
loader=raw(recipe['loader']['path'],recipe['loader']['sha256']).decode();expected_worker=[recipe['python']['path'],'-I','-B','-c',loader,*map(str,sources['worker'])]
check('reviewed exact worker argv',recipe['worker_command_argv']==expected_worker)
expected_root=[recipe['python']['path'],'-I','-B','-c',loader,str(sources['launcher'][0]),sources['launcher'][1],str(sources['root_source'][0]),sources['root_source'][1]]
collection_ref=ref(O/'tool-terminal-collection.json','e508c672af240cdea6ee615ca2a1805f6c177f6df527d7249aaa7455f4099946');collection=doc(**{'p':collection_ref['path'],'h':collection_ref['sha256']})
outcome_ref=ref(O/'outer-outcome.json','ad1a034f4de1a231a28d20f875b6f12eb97007a7e9567925424e74dff3680a08');outcome=doc(outcome_ref['path'],outcome_ref['sha256'])
post={'__name__':'_pure_metadata_post'};exec(compile(source_bytes['post'],str(sources['post'][0]),'exec'),post)
fn=next(n for n in ast.parse(source_bytes['post']).body if isinstance(n,ast.FunctionDef)and n.name=='validate_collection');text=ast.get_source_segment(source_bytes['post'].decode(),fn)
for a,b in [('hol_remaining100_completed_audit_actual_tool_terminal_collection_v1','promotion_generation4_preservation_actual_tool_terminal_collection_v1'),("canon(outcome) + '\\n'","json.dumps(outcome,sort_keys=True,allow_nan=False) + '\\n'")]:need(text.count(a)==1,'exact post adapter occurrence');text=text.replace(a,b)
exec(compile(text,'<two explicit preservation terminal adaptations>','exec'),post);post['validate_collection'](collection,expected_root,outcome)
check('full11 actual start/all polls/exit0 exact chunks',collection['session_id']==46479 and [x['tool_result']['chunk_id']for x in [collection['start'],*collection['collections']]]==['6813f6','9b3c56','8fda98'])
exact(outcome,'schema started_utc finished_utc outer_exit_code status command_argv attempt receipt_sha256 runner_status proof_acceptance usable_as_origin full_port_complete')
check('successful retained outer outcome',outcome['schema']=='promotion_generation4_preservation_outer_outcome_v1'and type(outcome['outer_exit_code'])is int and outcome['outer_exit_code']==0 and outcome['status']==outcome['runner_status']=='command_passed_not_proof_accepted'and outcome['attempt']==str(J)and outcome['usable_as_origin']is False);false(outcome)
check('outer exact worker command',outcome['command_argv']==expected_worker)
receipt_ref=ref(J/'receipt.json','77097b69ef49a9cdee2c5e3482a298bee7338480bd5ec463bfed614c7a32738e');receipt=doc(receipt_ref['path'],receipt_ref['sha256']);need(outcome['receipt_sha256']==receipt_ref['sha256'],'outer receipt link')
exact(receipt,'schema started_utc command cwd runner_sha256 full_port_complete proof_acceptance scope policy status exit_code failure executable inputs expected_outputs minimum_headroom_bytes sampled_peak_group_rss_bytes leader outputs finished_utc elapsed_seconds children_peak_rss_kib children_peak_scope evidence_files');false(receipt)
check('actual supervised receipt successful no stop or failure',receipt['schema']==1 and type(receipt['exit_code'])is int and receipt['exit_code']==0 and receipt['status']=='command_passed_not_proof_accepted'and receipt['failure']is None)
check('runner source executable and command provenance',receipt['runner_sha256']==sources['runner'][1]and receipt['executable']==recipe['python']and receipt['command']==expected_worker and receipt['cwd']==str(R))
files=receipt['evidence_files'];exact(files,'admission.json command.log final-memory.json request.json samples.jsonl');retained={n:raw(J/n,d)for n,d in files.items()};request=strict(retained['request.json']);admission=strict(retained['admission.json']);final_memory=strict(retained['final-memory.json']);samples=[strict(line)for line in retained['samples.jsonl'].splitlines()]
exact(request,'schema started_utc command cwd runner_sha256 full_port_complete proof_acceptance scope policy status exit_code failure executable inputs expected_outputs');check('request exact initial receipt fields',all(same(v,receipt[k])for k,v in request.items()if k not in ('status','exit_code'))and request['status']=='not_started'and request['exit_code']is None)
policy=receipt['policy'];expected_policy={'timeout_seconds':600,'rss_cap_bytes':2*2**30,'reserve_bytes':7*2**30,'sampling_seconds':0.1,'admission':'headroom >= RSS cap + reserve','live':'headroom >= reserve; summed process-group RSS <= cap','warning':'sampling is not an allocation reservation or hard cgroup limit'};check('unchanged supervised policy',same(policy,expected_policy))
def memory(v):
    exact(v,'utc host_total_bytes host_available_bytes cgroups effective_headroom_bytes scope');utc(v['utc']);need(integer(v['host_total_bytes'],1)>=integer(v['host_available_bytes']),'memory host bounds');head=v['host_available_bytes'];need(type(v['cgroups'])is list and bool(v['cgroups']),'visible cgroups')
    need(v['scope']=='visible cgroup v2 ancestors; host ancestors outside namespace are unobservable','namespace limitation')
    for row in v['cgroups']:
        exact(row,'path usage_bytes limits_bytes events');integer(row['usage_bytes']);need(type(row['path'])is str and row['path'].startswith('/sys/fs/cgroup'),'recorded cgroup label');exact(row['limits_bytes'],'memory.max memory.high')
        for limit in row['limits_bytes'].values():
            if limit is not None:head=min(head,max(0,integer(limit)-row['usage_bytes']))
        need(type(row['events'])is dict,'events map')
        for n in row['events'].values():integer(n)
    need(integer(v['effective_headroom_bytes'])==head,'derived conservative headroom');return head
heads=[memory(admission)];check('initial nineGiB admission',heads[0]>=9*2**30);peak=0;last_elapsed=-1;last_time=utc(admission['utc']);leader=receipt['leader']
exact(leader,'pid pgrp ppid rss_bytes start_ticks state');check('recorded worker leader and parent',leader['pid']==leader['pgrp']==89266 and leader['ppid']==89263 and leader['start_ticks']==3320789)
for sample in samples:
    exact(sample,'elapsed_seconds memory members');elapsed=sample['elapsed_seconds'];need(type(elapsed)in(int,float)and math.isfinite(elapsed)and last_elapsed<=elapsed<=600,'sample elapsed chronology');last_elapsed=elapsed;heads.append(memory(sample['memory']));instant=utc(sample['memory']['utc']);need(last_time<=instant,'sample UTC chronology');last_time=instant;need(type(sample['members'])is list,'sample members');seen=set();rss=0
    for row in sample['members']:
        exact(row,'pid pgrp ppid rss_bytes start_ticks state');pid=integer(row['pid'],1);need(pid not in seen and row['pgrp']==leader['pgrp'],'unique owned group members');seen.add(pid);rss+=integer(row['rss_bytes']);integer(row['ppid']);integer(row['start_ticks'],1)
        if pid==leader['pid']:need(row['start_ticks']==leader['start_ticks']and row['ppid']==leader['ppid'],'same observed leader identity')
    need(rss<=2*2**30 and heads[-1]>=7*2**30,'sampled RSS/reserve');peak=max(peak,rss)
check('all120 raw samples and exact resource aggregates',len(samples)==120 and receipt['sampled_peak_group_rss_bytes']==peak and receipt['minimum_headroom_bytes']==min(heads));memory(final_memory)
check('final cgroup ancestry/oom counters unchanged',[x['path']for x in admission['cgroups']]==[x['path']for x in final_memory['cgroups']]and all(b['events'].get(k,0)<=a['events'].get(k,0)for a,b in zip(admission['cgroups'],final_memory['cgroups'])for k in ('oom','oom_kill')))
check('receipt duration within timeout',type(receipt['elapsed_seconds'])in(int,float)and 0<=last_elapsed<=receipt['elapsed_seconds']<=600)
preflight=doc(O/'preflight.json','e6f6d0ab663cc5c36b85cedd1ed4a1a44c9c791b4bbd13cf15cb194eabf3caa5');start=doc(O/'launch-start.json','59e3a90d5a8aeae4a2b8a38dd0780df65180c52654d6d8f7d2cf8d365d53bb7a');scan_path=O/'group-absence.json';scan=doc(scan_path,receipt['inputs'][str(scan_path)])
check('root start source pin/launcher identity',start['root_review_sha256']==sources['root_source'][1]and start['launcher_pid']==leader['ppid']);false(start);false(preflight)
check('preflight exact350/29 admission/policy/command',preflight['root_serial_slot_assigned']is True and preflight['required_absent_pids']==history['required_absent_pids']and len(history['leaders'])==350 and len(history['required_absent_pids'])==29 and preflight['policy']==recipe['policy']and preflight['command_argv']==expected_worker and preflight['group_absence']==scan)
check('retained fresh root resource admission',memory(preflight['memory'])>=9*2**30 and integer(preflight['disk_free_bytes'])>=2*2**30)
exact(scan,'started_utc finished_utc groups observations members errors disappeared');check('full strict group absence record',scan['groups']==sorted({v['pgrp']for v in history['leaders']})and len(scan['groups'])==350 and scan['members']==scan['errors']==scan['disappeared']==[])
scan_defs={'require','integer','utc','parse_proc_stat','validate_leader'};nodes=[n for n in ast.parse(source_bytes['scan_source']).body if isinstance(n,ast.FunctionDef)and n.name in scan_defs];ns={'Path':Path,'datetime':datetime,'re':re};exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pure frozen proc parser only>','exec'),ns)
observations={}
for row in scan['observations']:
    need(row['pid']not in observations,'duplicate retained observed PID');need(same(ns['parse_proc_stat'](row['raw_stat'],row['pid']),row),'raw stat exact retained identity');observations[row['pid']]=row
check('all350 groups and29 controls absent in retained scan',not({r['pgrp']for r in observations.values()}&set(scan['groups']))and not(set(observations)&set(history['required_absent_pids'])))
chain=[];pid=start['launcher_pid'];seen=set()
while pid in observations and pid not in seen:seen.add(pid);chain.append(observations[pid]);pid=observations[pid]['ppid']
check('all actual launcher ancestry rows retained',chain==preflight['launcher_observed_ancestry']and [r['pid']for r in chain]==[89263,89262,89261,89259,599])
need(utc(root_source['recorded_utc'])<=utc(start['recorded_utc'])<=utc(outcome['started_utc'])<=utc(scan['started_utc'])<=utc(scan['finished_utc'])<=utc(preflight['recorded_utc'])<=utc(receipt['started_utc'])<=utc(admission['utc'])<=last_time<=utc(final_memory['utc'])<=utc(receipt['finished_utc'])<=utc(outcome['finished_utc'])<=utc(collection['recorded_utc']),'complete retained event chronology');checks.append('complete source/launch/scan/admission/samples/receipt/terminal chronology')
expected_inputs=dict(preflight['checked_inputs'])
for p,h in recipe['exact_input_sha256'].items():need(expected_inputs.get(p)==h,'recipe input authenticated by preflight')
for p in (sources['root_source'][0],sources['launcher'][0]):need(expected_inputs.get(str(p))==checked[str(p)],'root source input retained')
expected_inputs.update({str(p):checked[str(p)]for p in (O/'preflight.json',O/'launch-start.json',scan_path)})
check('all1082 receipt inputs exact root launcher closure',receipt['inputs']==expected_inputs and len(expected_inputs)==1082)
manifest_ref=ref(D/'archive-manifest.json','3565a313c966290fb2274003f33e1fafd3edd234743d8702bbabbf1881135608');manifest=doc(manifest_ref['path'],manifest_ref['sha256']);inventory_sha='bf1834c02f90f3ac514dd6fc32e64799413ad05dc75c9f98f3006927a0651394';before_raw=raw(D/'inventory-before.json',inventory_sha);after_raw=raw(D/'inventory-after.json',inventory_sha);inventory=strict(before_raw)
check('identical full before/after inventory bytes',before_raw==after_raw and len(inventory)==13339 and manifest['members']==13339 and manifest['inventory_before_sha256']==manifest['inventory_after_sha256']==inventory_sha)
exact(manifest,'schema recorded_utc status archive inventory_before_sha256 inventory_after_sha256 pins members single_gzip_envelope_crc_size_eof_checked tar_end_zero_padding_bytes outer_session outer_exit_code successful_markers original_partial_reuse fresh_compiles failure source_before_sha256 retained_history fresh_absence_claimed_by_worker originals_unchanged whole_generation_preserved kernel_executed usable_as_origin proof_acceptance full_port_complete scope');false(manifest)
check('source-defined manifest scope retained',manifest['scope']=='Readonly failed-generation preservation. No successful proof or audit; source repair may follow.')
check('worker manifest exact historical failure and preservation scope',manifest['schema']=='persistent_string_promotion_failed_generation_preservation_v4'and manifest['outer_session']==35992 and manifest['outer_exit_code']==1 and manifest['successful_markers']==687 and manifest['original_partial_reuse']==577 and manifest['fresh_compiles']==110 and manifest['whole_generation_preserved']is True and manifest['originals_unchanged']is True and manifest['single_gzip_envelope_crc_size_eof_checked']is True and all(manifest[k]is False for k in ('fresh_absence_claimed_by_worker','kernel_executed','usable_as_origin')))
archive={'path':str(ARCHIVE),'sha256':'8d273cca4b401d34896fe8e0f641aaafc0d9d306640fa98aea4847741e43e499','bytes':44581916};check('archive descriptor and padding metadata',manifest['archive']==archive and 1024<=integer(manifest['tar_end_zero_padding_bytes'])<=11264)
outputs={str(D/'inventory-before.json'):inventory_sha,str(D/'inventory-after.json'):inventory_sha,str(ARCHIVE):archive['sha256'],str(D/'archive-manifest.json'):manifest_ref['sha256']};check('all four exact output hash declarations and expected paths',receipt['outputs']==outputs and receipt['expected_outputs']==recipe['expected_output_paths']==list(outputs))
expected_log={'manifest':str(D/'archive-manifest.json'),'manifest_sha256':manifest_ref['sha256'],'archive':archive,'members':13339};check('exact worker stdout including nested archive construction order',retained['command.log']==(json.dumps(expected_log)+'\n').encode())
gen_files=gen_dirs=gen_bytes=0;by_path={}
for name,row in inventory.items():
    fields='path kind mode uid gid dev ino nlink size mtime_ns ctime_ns'+(' sha256'if row.get('kind')=='file'else'');exact(row,fields);p=Path(row['path']);need(p.is_absolute()and str(p)==row['path']and '..'not in p.parts,'historical canonical inventory label');need(row['path']not in by_path,'unique inventory path');by_path[row['path']]=row
    for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns'):integer(row[k])
    need(row['kind']in('file','directory'),'ordinary inventory kind')
    if row['kind']=='file':need(stat.S_ISREG(row['mode'])and row['nlink']==1,'recorded regular single-link');digest(row['sha256'])
    else:need(stat.S_ISDIR(row['mode'])and row['nlink']>=1,'recorded real directory')
    if name=='generation'or name.startswith('generation/'):
        need(p==BUILD if name=='generation'else p==BUILD/name.removeprefix('generation/'),'complete generation member mapping')
        if row['kind']=='file':gen_files+=1;gen_bytes+=row['size']
        else:gen_dirs+=1
    else:need(name=='controls/'+str(p).lstrip('/')and not p.is_relative_to(BUILD),'outside control member mapping')
check('complete recorded failed build census',gen_files==12391 and gen_dirs==716 and gen_bytes==97118530)
pins=doc(A/'complete-control-pins.json','f3bd7d197b4dbc969f27f277e75f08e55b8cdd920369614d975ecfb8e9dfed79');check('manifest exact1043 reviewed controlpins',manifest['pins']==pins and len(pins)==1043)
for p,h in pins.items():need(p in by_path and by_path[p]['kind']=='file'and by_path[p]['sha256']==h,'complete pinned archive member coverage')
check('current worker itself archived',by_path[str(sources['worker'][0])]['sha256']==sources['worker'][1])
old_sha='5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f';before_source=raw(BEFORE,old_sha)
check('historical canonical and staged source join retained before-copy',manifest['source_before_sha256']==old_sha and by_path[str(CANONICAL)]['sha256']==by_path[str(BUILD/CANONICAL.name)]['sha256']==old_sha and by_path[str(CANONICAL)]['size']==by_path[str(BUILD/CANONICAL.name)]['size']==len(before_source))
failed=doc(C/'persistent-string-promotion-generation4-preservation-attempt01-root-failure-v1.json','1d8a6f85ac59f4156016309cbe2c7aec9c4cc6f5459d4a9bfafc1b544fb6b0c5')
for original,d in failed['retained_attempt_files'].items():
    raw(d['path'],d['sha256'])
    for p in (original,d['path']):need(p in by_path and by_path[p]['sha256']==d['sha256']and by_path[p]['size']==d['bytes'],'prior failed attempt original/copy in archive')
old_receipt_ref=next(d for p,d in failed['retained_attempt_files'].items()if p.endswith('/receipt.json'));old_receipt=doc(old_receipt_ref['path'],old_receipt_ref['sha256']);check('all1028 failed preservation input declarations covered',len(old_receipt['inputs'])==1028 and all(p in by_path and by_path[p]['sha256']==h for p,h in old_receipt['inputs'].items()))
failed_collection_ref=ref(E/'persistent-string-promotion-gate-materialization-root-launch-v1/guard-tool-terminal-collection.json','2413aa29d95d71b7e253169d045833ae9b5152b64d39f4865e237f72ea7067c9');failed_collection=doc(failed_collection_ref['path'],failed_collection_ref['sha256']);check('original failed producer collection anchor',failed_collection['session_id']==35992 and type(failed_collection['tool_result']['exit_code'])is int and failed_collection['tool_result']['exit_code']==1)
proof_history=doc(manifest['retained_history']['path'],manifest['retained_history']['sha256']);check('manifest retained original349/25 proof-history',manifest['retained_history']==recipe['failed_proof_history']and len(proof_history['leaders'])==349 and len(proof_history['required_absent_pids'])==25)
root_actual_ref=ref(C/'persistent-string-promotion-generation4-preservation-root-actual-review-v1.json','a70c1c8b32dacf0069d7a5abbd6165abc767d49ec8b6eae1caef803f63b02ded');root_actual=doc(root_actual_ref['path'],root_actual_ref['sha256']);false(root_actual)
check('root separately rehashed archive without independent decode',root_actual['issuer']=='root'and root_actual['archive']==archive and root_actual['archive_digest_rechecked']is True and root_actual['archive_independently_decoded_by_root']is False and root_actual['whole_failed_generation_preserved']is True and root_actual['originals_unchanged_during_preservation']is True)
check('root next historical group/control union351/33',root_actual['new_worker_leader']==leader and root_actual['new_control_rows']==chain[:-1]and root_actual['required_next_history_groups']==351 and root_actual['required_next_control_count']==33)
need(str(ARCHIVE)not in checked and str(CANONICAL)not in checked,'no forbidden direct byte-check claims')
details={'schema':'promotion_generation4_preservation_independent_actual_metadata_review_v1','reviewer':'v8_binder_resume','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'metadata_review_passed':True,'blocking_findings':[],'checks':checks,'check_count':len(checks),'metadata_and_source_files_independently_hashed':dict(checked),'metadata_bytes_read_including_repeated_descriptors':bytes_read,'archive_descriptor_only':archive,'archive_digest_basis':'Exact successful actual supervised receipt output, reviewed worker manifest/stdout, and separately source-bound root actual digest recheck a70c1c8b. Peer did not open or hash archive bytes.','archive_member_and_originals_basis':'Exact reviewed worker08c998 ran through full gzip CRC/EOF, every tar member/content/metadata, zero padding and all three inventory observations before the actual successful terminal. Peer independently checked both complete retained inventories, all declared hash joins, raw receipt/request/resources and exact full terminal.','independent_archive_payload_rehash_performed':False,'independent_archive_decode_or_tar_member_byte_read_performed':False,'independent_runtime_payload_rehash_performed':False,'whole_generation_preserved':True,'originals_unchanged_during_worker_observation':True,'canonical_source_historical_label':str(CANONICAL),'retained_before_source':ref(BEFORE,old_sha),'live_canonical_source_opened_or_old_hash_asserted':False,'original_failed_collection':failed_collection_ref,'successful_preservation_collection':collection_ref,'manifest':manifest_ref,'inventories':[ref(D/'inventory-before.json',inventory_sha),ref(D/'inventory-after.json',inventory_sha)],'receipt':receipt_ref,'root_actual_digest_and_metadata_review':root_actual_ref,'complete_inventory_members':13339,'generation_files':gen_files,'generation_directories':gen_dirs,'generation_recorded_bytes':gen_bytes,'preserved_failed_attempt_raw_original_and_copy_files':5,'preserved_failed_attempt_input_declarations':1028,'successful_receipt_input_declarations':1082,'raw_resource_samples':len(samples),'sampled_peak_group_rss_bytes':peak,'minimum_observed_headroom_bytes':min(heads),'new_worker_leader':leader,'new_control_rows':chain[:-1],'next_historical_groups_controls':[351,33],'current_process_absence_or_resource_measurement_performed_by_peer':False,'actual_job_or_compiler_started_by_peer':False,'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False}
out=H/'review-details.json'
with out.open('x')as f:json.dump(details,f,sort_keys=True,indent=2,allow_nan=False);f.write('\n')
print(json.dumps({'details':ref(out,sha(out.read_bytes())),'check_count':len(checks),'metadata_checked_file_count':len(checked),'metadata_review_passed':True,'archive_rehashed_or_decoded_by_peer':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
