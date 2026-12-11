"""Finite actual metadata and raw archive hash review; no archive decoding or workers."""
import ast,datetime,hashlib,json,math,os,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';HERE=Path(__file__).parent
A=E/'persistent-string-promotion-generation5-preservation-actual-v1';D=E/'persistent-string-promotion-failure-v5';H=E/'persistent-string-promotion-generation5-preservation-source-v1';M=E/'persistent-string-promotion-generation5-preservation-metadata-v1'
B=Path('/workspace/.proof-native/linux-persistent-string-promotion-v5')
J=Path('/workspace/.proof-native/persistent-string-promotion-generation5-preservation-jobs-v1/20261211T011402-253e8f5a5d06410a97ae7e9c28e0dac9')
checked={};identities={};checks=[]
def identity(s):return {k:getattr(s,'st_'+k) for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')}
def data(p,want=None,retain=True):
 p=Path(p);before=p.lstat();assert stat.S_ISREG(before.st_mode) and before.st_nlink==1 and p.resolve(strict=True)==p
 h=hashlib.sha256();pieces=[]
 with p.open('rb') as f:
  assert identity(os.fstat(f.fileno()))==identity(before)
  while chunk:=f.read(1048576):
   h.update(chunk)
   if retain:pieces.append(chunk)
  assert identity(os.fstat(f.fileno()))==identity(before)
 assert identity(p.lstat())==identity(before) and p.resolve(strict=True)==p
 digest=h.hexdigest()
 if want is not None:assert digest==want,(str(p),digest,want)
 checked[str(p)]=digest;identities[str(p)]=identity(before)
 return b''.join(pieces)
def doc(p,want=None):return json.loads(data(p,want))
def check(name,value):assert value,name;checks.append(name)
def utc(v):
 d=datetime.datetime.fromisoformat(v.replace('Z','+00:00'));assert d.tzinfo is not None;return d
rootpath=C/'persistent-string-promotion-generation5-preservation-root-source-review-v1.json';rootsha='49302f723a68e89f03e2b109e1a2deafab8894fd9dbed9a5437adac1632fb5c5';root=doc(rootpath,rootsha)
recipe=doc(H/'launch-recipe.json','1b66732ff31c54b89db0771fa6dd4aea6ba9d9ea76633c77e2579aa5cc0769ee')
worker=data(H/'worker.py','19e8e4ae57b7e973a2f38f4409fcae19938413f793669d0a50cb1d0a79df736a').decode();wt=ast.parse(worker);pin_node=next(n.value for n in wt.body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='PINS');pins=ast.literal_eval(pin_node.generators[0].iter.func.value)
data(C/'linux_job.py','d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6')
data(E/'persistent-string-promotion-generation5-preservation-root-source-v1/launch.py','aca32de3871608c89ec2b37d5e4040ac984abd77962f9cf27d98d315de99aacf')
hist=doc(M/'history.json','f1bf116668eb1c75d3dcc5bc1025a484e8eb024320a7d45ac801c487586b2113')
declared=doc(M/'declared-command-inputs.json','e1b11937745e2ba50530d0e37de91be2d72752de912632778d4ead5f0dc81687');markers=doc(M/'marker-pins.json','75acea23a6bd921c30d86d899d26ed69f83cea611717c242234521897338a783')
start=doc(A/'launch-start.json','dbf86de3c7bb9188f85f9c6dbedaf66d52f8cfc1c6d4cae5726de0f8370d4e4b');pf=doc(A/'preflight.json','6488b9b37027251df5d86a1c8cf6844901f07d9c768994e21f187bfca8f6a729');scan=doc(A/'group-absence.json');out=doc(A/'outer-outcome.json','51b616b36de6f1ad9acdd3801208492eb8cf672474412204589f0001eb6f7ddf');collection=doc(A/'tool-terminal-collection.json','b45a387a945edda08a5d3cff40dc075cb46be2dcd35d8c97eb844fa9080d7d1c')
receipt=doc(J/'receipt.json','adfb505da98b033b9682793935c39529cce900745ca8e2061a88c5d796314455')
check('exact six job files',set(p.name for p in J.iterdir())=={'receipt.json','request.json','admission.json','final-memory.json','samples.jsonl','command.log'})
check('receipt raw evidence closed five files',set(receipt['evidence_files'])=={'request.json','admission.json','final-memory.json','samples.jsonl','command.log'})
raw={name:data(J/name,h) for name,h in receipt['evidence_files'].items()}
request=json.loads(raw['request.json']);admit=json.loads(raw['admission.json']);final=json.loads(raw['final-memory.json']);samples=[json.loads(x) for x in raw['samples.jsonl'].splitlines()]
check('actual archive outcome receipt binding',out['attempt']==str(J) and out['receipt_sha256']==checked[str(J/'receipt.json')] and type(out['outer_exit_code'])is int and out['outer_exit_code']==0 and out['status']==out['runner_status']=='command_passed_not_proof_accepted')
check('inner actual receipt success no failure or stop normalization',type(receipt['exit_code'])is int and receipt['exit_code']==0 and receipt['status']=='command_passed_not_proof_accepted' and receipt['failure'] is None and 'stop_action'not in receipt)
check('exact selected worker command across contexts',out['command_argv']==pf['command_argv']==receipt['command']==request['command']==recipe['worker_command_argv'])
check('original root authorization exact',start['root_review_sha256']==rootsha and root['source_review_passed'] is True and root['actual_preservation_authorized_after_fresh_serial_admission'] is True and root['proof_acceptance'] is False and root['full_port_complete'] is False)
expected_checked={**root['checked_files'],**recipe['exact_input_sha256'],str(rootpath):rootsha,recipe['python']['path']:recipe['python']['sha256'],str(E/'launch-persistent-string-promotion-actual-v9.py'):'c56b5ef1ceab031936659f1c95c5d086150a3127f5d7303032e373a3fcfa9a6f'}
check('exact2547 preflight input metadata map',pf['checked_inputs']==expected_checked and len(expected_checked)==2547)
expected_inputs={**expected_checked,**{str(A/n):checked[str(A/n)] for n in ('launch-start.json','preflight.json','group-absence.json')}}
check('exact2550 supervised input closure metadata',receipt['inputs']==request['inputs']==expected_inputs and len(expected_inputs)==2550)
check('request conserved frozen pre-run fields',all(request[k]==receipt[k] for k in ('schema','started_utc','command','cwd','runner_sha256','full_port_complete','proof_acceptance','scope','policy','executable','inputs','expected_outputs')) and request['status']=='not_started' and request['exit_code'] is None and request['failure'] is None)
check('runner and executable fixed descriptors',receipt['runner_sha256']==recipe['runner']['sha256'] and receipt['executable']==recipe['python'] and receipt['cwd']==str(R))
check('all four output paths exact',receipt['expected_outputs']==request['expected_outputs']==recipe['expected_output_paths'] and set(receipt['outputs'])==set(recipe['expected_output_paths']))
check('retained full absence report exact preflight',pf['group_absence']==scan and not scan['errors'] and not scan['members'] and not scan['disappeared'] and len(scan['groups'])==466)
check('retained466 leader group set exact history',scan['groups']==sorted(x['pgrp'] for x in hist['leaders']))
check('retained38 controls absent and exact',pf['required_absent_pids']==hist['required_absent_pids'] and len(pf['required_absent_pids'])==38 and not (set(pf['required_absent_pids'])&{x['pid'] for x in scan['observations']}))
check('retained fresh admission resources and policy',pf['root_serial_slot_assigned'] is True and pf['disk_free_bytes']>=2*2**30 and pf['memory']['effective_headroom_bytes']>=9*2**30 and pf['policy']==recipe['policy'])
check('supervised policy600s2GiB7GiBsample01',all(receipt['policy'][k]==recipe['policy'][k] for k in ('timeout_seconds','rss_cap_bytes','reserve_bytes','sampling_seconds')) and 0<receipt['elapsed_seconds']<600)
leader=receipt['leader'];check('actual leader and observed launcher exact',leader=={'pgrp':109919,'pid':109919,'ppid':109916,'rss_bytes':0,'start_ticks':4104705,'state':'R'} and start['launcher_pid']==109916 and pf['launcher_observed_ancestry'][0]['pid']==109916)
check('one new archive leader distinct prior466',leader['pgrp']not in {x['pgrp'] for x in hist['leaders']})
ancestry=pf['launcher_observed_ancestry'];check('raw observed ancestry chain retained',[(x['pid'],x['ppid']) for x in ancestry]==[(109916,109915),(109915,109914),(109914,109912),(109912,599),(599,0)] and all(x in scan['observations'] for x in ancestry))
def memory(m):
 candidates=[m['host_available_bytes']]
 for g in m['cgroups']:
  for limit in g['limits_bytes'].values():
   if limit is not None:candidates.append(max(0,limit-g['usage_bytes']))
 return m['effective_headroom_bytes']==min(candidates)
check('all120 samples and memory arithmetic exact',len(samples)==120 and all(memory(x['memory']) for x in samples) and all(memory(x) for x in (admit,final,pf['memory'])))
check('all sample elapsed strictly increasing bounded',all(type(x['elapsed_seconds'])in(int,float) and math.isfinite(x['elapsed_seconds']) and 0<x['elapsed_seconds']<receipt['elapsed_seconds'] for x in samples) and all(a['elapsed_seconds']<b['elapsed_seconds'] for a,b in zip(samples,samples[1:])))
check('sample member identities stay same owned group',all(type(m['rss_bytes'])is int and m['rss_bytes']>=0 and m['pgrp']==leader['pgrp'] and (m['pid']!=leader['pid'] or m['start_ticks']==leader['start_ticks']) for x in samples for m in x['members']))
peak=max(sum(m['rss_bytes'] for m in x['members']) for x in samples);minimum=min([admit['effective_headroom_bytes']]+[x['memory']['effective_headroom_bytes'] for x in samples])
check('sampled peak and minimum exact receipt aggregates',peak==receipt['sampled_peak_group_rss_bytes']==117145600 and minimum==receipt['minimum_headroom_bytes']==31489376256)
check('no sample exceeds RSS cap or reserve',peak<=2*2**30 and minimum>=7*2**30 and admit['effective_headroom_bytes']>=9*2**30)
check('cgroup ancestry and OOM counters stable',len(admit['cgroups'])==len(final['cgroups']) and all(a['path']==b['path'] and all(b['events'].get(k,0)<=a['events'].get(k,0) for k in ('oom','oom_kill')) for a,b in zip(admit['cgroups'],final['cgroups'])))
check('root launch preflight receipt outcome collection chronology',utc(root['recorded_utc'])<=utc(start['recorded_utc'])<=utc(pf['recorded_utc'])<=utc(receipt['started_utc'])<=utc(receipt['finished_utc'])<=utc(out['finished_utc'])<=utc(collection['recorded_utc']))
check('sample UTC strictly within supervised interval',all(utc(receipt['started_utc'])<=utc(x['memory']['utc'])<=utc(receipt['finished_utc']) for x in samples) and all(utc(a['memory']['utc'])<utc(b['memory']['utc']) for a,b in zip(samples,samples[1:])))
report=doc(D/'archive-manifest.json','33df4970b386f0236ebac7612611694a805dfe5dbc03b9e0c887e5b3bdc2b2f9');before_bytes=data(D/'inventory-before.json','bb5f0e0b68f1f7160f0d6e15a0eea72a9ed646274bdd6d5b0db70594a5681c21');after_bytes=data(D/'inventory-after.json',report['inventory_after_sha256']);inventory=json.loads(before_bytes)
check('before and after inventory bytes identical',before_bytes==after_bytes and report['inventory_before_sha256']==report['inventory_after_sha256'])
archive=D/'whole-failed-generation.tar.gz';check('exact archive descriptor',report['archive']=={'path':str(archive),'sha256':'6080e94cbed49f297ad236c1c3b8fe49aa0fcde57b237719e545982d04d9059c','bytes':44407803})
data(archive,report['archive']['sha256'],retain=False);check('raw archive actual bytes length and SHA',identities[str(archive)]['size']==report['archive']['bytes'])
check('receipt outputs exact freshly checked four digests',receipt['outputs']=={p:checked[p] for p in recipe['expected_output_paths']})
check('manifest exact worker failedsource history facts',report['schema']=='persistent_string_promotion_failed_generation_preservation_v5' and report['pins']==pins and report['retained_history']==recipe['history'] and report['outer_session']==73700 and report['outer_exit_code']==1 and report['source_before_sha256']=='31b28fa5d3ce18ed663188c376c601727b74afc568075b0997d8c0092a0dc280')
check('worker complete-readback claims retained separately',report['whole_generation_preserved'] is True and report['originals_unchanged'] is True and report['single_gzip_envelope_crc_size_eof_checked'] is True and report['tar_end_zero_padding_bytes']==8192 and report['members']==len(inventory)==13289)
check('no unsupported proof or source-line claim',report['kernel_executed'] is False and report['fresh_absence_claimed_by_worker'] is False and report['usable_as_origin'] is False and 'no diagnostic source line' in report['failure'])
check('all negative acceptance flags retained',all(x['proof_acceptance'] is False and x['full_port_complete'] is False for x in (root,start,pf,out,receipt,request,collection,report)))
generation={k:v for k,v in inventory.items() if k=='generation'or k.startswith('generation/')}
check('exact failedtree member census',sum(x['kind']=='file' for x in generation.values())==12411 and sum(x['kind']=='directory' for x in generation.values())==718 and sum(x['size'] for x in generation.values() if x['kind']=='file')==99085223)
check('inventory row physical type and paths self-consistent',all(v['kind']in('file','directory') and Path(v['path']).is_absolute() and (stat.S_ISREG(v['mode']) and v['nlink']==1 if v['kind']=='file' else stat.S_ISDIR(v['mode'])) for v in inventory.values()))
check('generation namespace exact stored path mapping',all(v['path']==str(B) if k=='generation' else v['path']==str(B/k[len('generation/'):]) for k,v in generation.items()))
def member(p):
 q=Path(p)
 try:return 'generation/'+str(q.relative_to(B))
 except ValueError:return 'controls/'+str(q).lstrip('/')
check('every worker declared pin matches corresponding inventory row',all(member(p)in inventory and inventory[member(p)]['kind']=='file' and inventory[member(p)]['path']==p and inventory[member(p)]['sha256']==h for p,h in pins.items()))
check('entire declared failedproof input and raw closure present',all(inventory[member(p)]['sha256']==h for p,h in {**declared['declared_inputs'],**declared['declared_raw_evidence'],**{x['path']:x['sha256'] for x in declared['command_receipts']}}.items()))
check('all689 marker hashes and new worker archived',all(inventory[member(p)]['sha256']==h for p,h in markers['checked_files'].items()) and inventory[member(str(H/'worker.py'))]['sha256']==checked[str(H/'worker.py')])
check('manifest689577112 boundary exact',report['successful_markers']==689 and report['original_partial_reuse']==577 and report['fresh_compiles']==112)
log=json.loads(raw['command.log']);check('worker emitted exact final manifest and archive',log=={'manifest':str(D/'archive-manifest.json'),'manifest_sha256':checked[str(D/'archive-manifest.json')],'archive':report['archive'],'members':13289})
data(archive,report['archive']['sha256'],retain=False)
for p,h in list(checked.items()):
 if p!=str(archive):data(p,h)
check('final finite evidence and archive hashes stable',True)
result={'schema':'persistent_string_promotion_generation5_independent_actual_details_v1','checks_passed':len(checks),'checks':checks,'checked_files':checked,'read_identities_excluding_atime':identities,'actual_archive_sha256':checked[str(archive)],'actual_archive_bytes':44407803,'actual_inventory_members':13289,'generation_file_count':12411,'generation_directory_count':718,'generation_regular_bytes':99085223,'actual_session':64642,'actual_exit_code':0,'receipt_leader':leader,'observed_launcher_ancestry':ancestry,'resource_samples':120,'sampled_peak_group_rss_bytes':peak,'minimum_headroom_bytes':minimum,'input_descriptors_verified':2550,'original_input_payload_map_dereferenced':False,'independent_archive_payload_decode_performed':False,'worker_success_claims_complete_gzip_tar_readback':True,'worker_main_or_helpers_executed':False,'current_process_resource_scan_performed':False,'scope':'Independent finite actual metadata, receipt/resource series, source dispatch context, equal inventory and raw archive SHA checks. Complete archive member decoding was performed by the successful reviewed worker; this review does not independently decode payloads or rehash original failedtree/input payload maps. No current process absence claim is made beyond the recorded pre-admission scan.','proof_acceptance':False,'full_port_complete':False}
with (HERE/'review-details.json').open('x') as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({k:result[k] for k in ('checks_passed','actual_session','actual_exit_code','actual_archive_sha256','actual_archive_bytes','actual_inventory_members','resource_samples','sampled_peak_group_rss_bytes','minimum_headroom_bytes','independent_archive_payload_decode_performed','proof_acceptance','full_port_complete')},sort_keys=True))
