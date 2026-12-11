#!/usr/bin/env python3
"""Finite actual-evidence review; no subprocess, process scan, or archive decode."""
import argparse, ast, datetime, hashlib, json, math, os, pathlib, shlex, stat, types
R=pathlib.Path('/workspace/conleche-to-hol-rocq')
C=R/'verification/cloud'; E=C/'evidence'
H=E/'persistent-string-promotion-generation7-preservation-source-v1'
RH=E/'persistent-string-promotion-generation7-preservation-root-source-v1'
O=E/'persistent-string-promotion-generation7-preservation-actual-v1'
F=E/'persistent-string-promotion-failure-v7'
B=pathlib.Path('/workspace/.proof-native/linux-persistent-string-promotion-v7')
OWN=pathlib.Path(__file__).parent
parser=argparse.ArgumentParser(); modes=parser.add_mutually_exclusive_group(required=True); modes.add_argument('--metadata-only',action='store_true'); modes.add_argument('--root-final',action='store_true'); args=parser.parse_args()
checks=[]; checked={}
def need(ok,label):
    if not ok: raise AssertionError(label)
    checks.append(label)
def sha(data): return hashlib.sha256(data).hexdigest()
def identity(s): return tuple(getattr(s,'st_'+k) for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns'))
def raw(p, expected=None, retain=True):
    p=pathlib.Path(p); before=p.lstat()
    need(p.is_relative_to(C),'finite repository metadata or exact archive only')
    if p==F/'whole-failed-generation.tar.gz':
        need(args.root_final and not args.metadata_only and before.st_size==49276239,'exact root-only full compressed archive hash')
    else: need(p.suffix not in ('.gz','.vo','.glob','.v')and before.st_size<=32*2**20,'bounded metadata/source only; no native/object/archive payload')
    need(p.is_absolute() and p.resolve(strict=True)==p and stat.S_ISREG(before.st_mode) and before.st_nlink==1,'regular canonical input '+str(p))
    h=hashlib.sha256(); chunks=[]; n=0
    with p.open('rb') as stream:
        need(identity(os.fstat(stream.fileno()))==identity(before),'opened identity '+str(p))
        while chunk:=stream.read(1048576):
            h.update(chunk); n+=len(chunk)
            if retain: chunks.append(chunk)
        need(identity(os.fstat(stream.fileno()))==identity(before),'stream identity '+str(p))
    digest=h.hexdigest()
    need(identity(p.lstat())==identity(before) and n==before.st_size,'stable identity '+str(p))
    need(expected is None or digest==expected,'SHA256 '+str(p))
    checked[str(p)]=digest
    return b''.join(chunks) if retain else (digest,n)
def strict(data):
    def pairs(rows):
        d={}
        for k,v in rows:
            if k in d: raise ValueError('duplicate key '+k)
            d[k]=v
        return d
    def reject(v): raise ValueError('nonfinite '+v)
    return json.loads(data,object_pairs_hook=pairs,parse_constant=reject)
def doc(p,h=None): return strict(raw(p,h))
def ref(p): return {'path':str(p),'sha256':checked[str(p)]}
def write(p,d):
    data=(json.dumps(d,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    with pathlib.Path(p).open('xb') as stream: stream.write(data)
    return raw(p)
def flags(d): need(d['proof_acceptance'] is False and d['full_port_complete'] is False,'false proof/full flags')
def instant(s):
    t=datetime.datetime.fromisoformat(s); need(t.utcoffset()==datetime.timedelta(0),'UTC time'); return t

rootpath=C/'persistent-string-promotion-generation7-preservation-root-actual-review-v1.json'
root=doc(rootpath,'95a285b056af9e6e75697e90dc233f6505328175cd26d5f46ea6c40f6aabd7e2')
sourcepeerpath=C/'persistent-string-promotion-generation7-preservation-independent-source-review-v1.json'
sourcepeer=doc(sourcepeerpath,'a97d7afe23cecaefbb781e9beede2b5a53530cefbfabd85444dbc5f25f80b0fa')
rootsourcepath=C/'persistent-string-promotion-generation7-preservation-root-source-review-v1.json'
rootsource=doc(rootsourcepath,'29d1eac89f426781d0d6c8f393865c339e80664394f4814a61cb0d1f722ca9ac')
worker=raw(H/'worker.py','edaedfd4218799ced487473592ff69edce6a8aa361cf7da2288981d68b8eb0ee').decode()
raw(RH/'launch.py','1c0d8fe03c40f8f211b014b4ea0074ac0fbe4f9ac7224d00d0adc83c973be70d')
recipe=doc(H/'launch-recipe.json','bf55e265b5bdcd5f4c46de8ae8860bf085ef0b9039ba12c6484b40f02bc17793')
template=doc(RH/'command-template.json','85c69ab92a684198eb4508bad9fae1d8c700ccd21b60568b7f4373f1f676abb9')
need(sourcepeer['source_review_passed'] is True and sourcepeer['blocking_findings']==[],'independent reviewed worker/source')
pinexpr=next(n.value for n in ast.parse(worker).body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='PINS' for t in n.targets))
need(isinstance(pinexpr,ast.DictComp) and len(pinexpr.generators)==1,'reviewed PINS path conversion comprehension')
pins=ast.literal_eval(pinexpr.generators[0].iter.func.value)
need(len(pins)==3154,'3154 reviewed worker pins')

collpath=O/'tool-terminal-collection.json'
collection=doc(collpath,'9f70f030d380889cf8619ab8b7e0da7d75363db92cba6378cbb200e528eca034')
out=doc(O/'outer-outcome.json','c8ef0fa9bb860a6cf3f2cfbe4e88990f03cdb0a11016480f08045f41ed7484e0')
validatorpath=E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py'
validator=raw(validatorpath,'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3').decode()
names={'require','canon','same','strict_json','integer','utc','no_acceptance','validate_collection'}
nodes=[n for n in ast.parse(validator).body if isinstance(n,ast.FunctionDef) and n.name in names]
need({n.name for n in nodes}==names,'exact eight pure terminal-validator definitions')
# Only the expected collection schema is specialized. The declared template's
# default-separator stdout encoding replaces canon; no timing/session relaxation.
class Schema(ast.NodeTransformer):
    def visit_Constant(self,n):
        return ast.copy_location(ast.Constant('promotion_generation7_preservation_actual_tool_terminal_collection_v1'),n) if n.value=='hol_remaining100_completed_audit_actual_tool_terminal_collection_v1' else n
module=Schema().visit(ast.Module(body=nodes,type_ignores=[])); ast.fix_missing_locations(module)
ns={'json':json,'math':math,'datetime':datetime,'shlex':shlex,'ROOT':str(R)}
exec(compile(module,'<pure strict timed validator>','exec'),ns)
ns['canon']=lambda d:json.dumps(d,sort_keys=True,allow_nan=False)
argv=list(template['argv']); need(len(argv)==9 and argv[-1] is None and argv[-2]==str(rootsourcepath),'exact source-template null review slot')
argv[-1]=checked[str(rootsourcepath)]
def all_quoted_command(values):
    need(values==argv,'encoding adapter only for exact reviewed root argv')
    return ' '.join("'"+value.replace("'", "'\\''")+"'" for value in values)
need(collection['session_id']==87576 and shlex.split(collection['start']['arguments']['cmd'])==argv,'independent exact actual argv equality')
need(collection['start']['arguments']['cmd']==all_quoted_command(argv),'exact every-token POSIX single-quoted encoding')
ns['shlex']=types.SimpleNamespace(join=all_quoted_command)
ns['validate_collection'](collection,argv,out)
need(collection['session_id']==87576 and len(collection['collections'])==2,'actual session87576 and two polls')
calls=[collection['start'],*collection['collections']]
need([x['tool_result']['chunk_id'] for x in calls]==['c4b467','8c90a4','9565ee'],'exact three raw chunks')
need(len(calls)==3,'all exact observed returns retained in immutable collection; no invented sidecars')
for filename,call in zip(('tool-start-return.json','tool-poll001-return.json','tool-poll002-return.json'),calls):
    need(doc(O/filename)==call,'individual exact raw tool wrapper '+filename)
childdir=E/'persistent-string-promotion-generation7-preservation-terminal-independent-v1'
childpath=childdir/'review-v2.json'
child=doc(childpath,'486cd4666be02f8e19755a48b21285813e07b52beb180e0695bd068999707236')
childmanifest=doc(childdir/'manifest.json','c3e417246571313ef745379eb11ae8da5ff9f9f59cf7f4447964b9b85f594e41')
childfreeze=doc(childdir/'freeze.json','82f8bc7958b10a0a641f28f578ec7bca228d11538f14a66c1bf0e7a5e5de0ebe')
need(child['terminal_receipt_resource_review_passed'] is True and child['blocking_findings']==[] and child['check_count']==89,'separate independent terminal/resource review passed')
need(child['actual_session']==87576 and child['actual_chunks']==['c4b467','8c90a4','9565ee'] and child['actual_terminal_exit_code']==0,'separate peer exact actual identity')
need(child['archive_bytes_read'] is False and child['independent_archive_hash_performed'] is False and child['independent_archive_decode_performed'] is False,'separate metadata peer does not claim archive hash or decode')
flags(child)

need(out['outer_exit_code']==0 and out['status']==out['runner_status']=='command_passed_not_proof_accepted','actual successful preservation terminal')
need(out['command_argv']==recipe['worker_command_argv'],'exact seven-argument worker command')

attempt={}
for original,descriptor in root['retained_attempt_files'].items():
    p=pathlib.Path(descriptor['path']); need(p.parent==O/'retained-attempt' and pathlib.Path(original).parent==pathlib.Path(out['attempt']),'retained attempt path closure')
    attempt[p.name]=raw(p,descriptor['sha256'])
need(set(attempt)=={'receipt.json','request.json','admission.json','command.log','final-memory.json','samples.jsonl'},'exact six retained attempt files')
receipt=strict(attempt['receipt.json']); request=strict(attempt['request.json'])
need(sha(attempt['receipt.json'])==out['receipt_sha256']=='82921bae04938c87375ab977d00f03480fe921afe40e1d13319c01d1161c91ad','receipt bound by actual stdout')
need(receipt['status']=='command_passed_not_proof_accepted' and receipt['exit_code']==0 and receipt['failure'] is None,'worker successful receipt')
need(receipt['command']==out['command_argv'] and receipt['cwd']==str(R),'receipt command and cwd')
for k,v in receipt['evidence_files'].items(): need(sha(attempt[k])==v,'receipt raw evidence '+k)
for k in ('command','cwd','executable','inputs','expected_outputs','policy','runner_sha256','started_utc'):
    need(request[k]==receipt[k],'request/receipt equality '+k)
need(receipt['runner_sha256']=='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6','reviewed linux_job runner')
need(len(receipt['inputs'])==3218 and all(receipt['inputs'].get(p)==h for p,h in recipe['exact_input_sha256'].items()),'3156 recipe pins included in 3218 actual input declarations')
need(all(root['checked_files'].get(p)==h for p,h in receipt['inputs'].items()),'root independently hashed all 3218 actual inputs')
need(receipt['expected_outputs']==recipe['expected_output_paths'] and set(receipt['outputs'])==set(recipe['expected_output_paths']),'exact four output closure')
for k,v in recipe['policy'].items():
    if k!='lock': need(receipt['policy'][k]==v,'runtime resource policy '+k)
need(0<receipt['elapsed_seconds']<600 and receipt['elapsed_seconds']==12.691097427996283,'bounded actual elapsed')
need(receipt['leader']=={'pgrp':170841,'pid':170841,'ppid':170838,'rss_bytes':0,'start_ticks':6284786,'state':'R'},'exact preservation leader')
need(instant(out['started_utc'])<=instant(receipt['started_utc'])<=instant(receipt['finished_utc'])<=instant(out['finished_utc']),'receipt enclosed by actual outer timestamps')

pre=doc(O/'preflight.json','f6826fb643abfde31c990c0de591df62cc846bdf741f4dcbd4be8a271f03d14d')
start=doc(O/'launch-start.json','7aefa9b8053cbf844173176626cbf1b54ca1b94f782af3ecbb226af440bc4186')
absence=doc(O/'group-absence.json')
need(absence==pre['group_absence'] and absence['members']==[] and absence['errors']==[],'recorded launch group absence complete')
need(pre['root_serial_slot_assigned'] is True and pre['policy']==recipe['policy'] and pre['command_argv']==receipt['command'],'root admission and exact policy')
need(len(pre['required_absent_pids'])==64 and len(absence['groups'])==703,'prior history 703 groups/64 controls checked at launch')
need(pre['disk_free_bytes']>=2*1024**3 and pre['memory']['effective_headroom_bytes']>=9*1024**3,'recorded admission disk and memory')
anc=pre['launcher_observed_ancestry']
need([r['pid'] for r in anc]==[170838,170837,170836,170834,599] and [r['ppid'] for r in anc]==[170837,170836,170834,599,0],'full actual launcher ancestry')
for row in anc:
    tail=row['raw_stat'][row['raw_stat'].rfind(')')+2:].split()
    need(int(row['raw_stat'].split(' ',1)[0])==row['pid'] and tail[0]==row['state'] and int(tail[1])==row['ppid'] and int(tail[2])==row['pgrp'] and int(tail[19])==row['start_ticks'],'raw ancestry identity '+str(row['pid']))
need(root['new_control_rows']==anc[:-1] and root['new_worker_leader']==receipt['leader'],'root exact four controls; persistent service excluded')
need(root['required_next_history_groups']==704 and root['required_next_control_count']==68,'recorded next history vectors')

samples=[strict(x) for x in attempt['samples.jsonl'].splitlines() if x]
need(len(samples)==118,'118 retained raw resource samples')
elapsed=[x['elapsed_seconds'] for x in samples]
need(elapsed==sorted(elapsed) and 0<=elapsed[0]<=elapsed[-1]<=receipt['elapsed_seconds'],'resource chronology')
peak=max(sum(row['rss_bytes'] for row in x['members']) for x in samples)
heads=[x['memory']['effective_headroom_bytes'] for x in samples]
heads.extend(strict(attempt[k])['effective_headroom_bytes'] for k in ('admission.json','final-memory.json'))
need(peak==receipt['sampled_peak_group_rss_bytes']==124727296,'independent peak RSS aggregation')
need(min(heads)==receipt['minimum_headroom_bytes']==31000846336,'independent minimum headroom aggregation')
need(peak<2*1024**3 and min(heads)>=7*1024**3,'observed resource bounds respected')
for x in samples:
    instant(x['memory']['utc'])
    need(all(r['pgrp']==170841 for r in x['members']),'sample group membership')
    for cg in x['memory']['cgroups']:
        need(cg['events']['oom_kill']==0 and cg['events']['oom']==0,'sample no observed cgroup OOM')

manifestpath=F/'archive-manifest.json'
manifest=doc(manifestpath,'f94208a8a8c48a1c6ab5bd6cca0433a5056aa3ea99e52b9082beb189143fe081')
beforebytes=raw(F/'inventory-before.json','14c1e9db993664891bf29555c71d5754a3889ac78d57c366ed976b940908c37a')
afterbytes=raw(F/'inventory-after.json','14c1e9db993664891bf29555c71d5754a3889ac78d57c366ed976b940908c37a')
need(beforebytes==afterbytes,'byte-identical before/after inventories')
inventory=strict(beforebytes)
need(len(inventory)==manifest['members']==13392,'complete 13392-member inventory')
need(manifest['pins']==pins and manifest['inventory_before_sha256']==manifest['inventory_after_sha256']==sha(beforebytes),'worker pins and inventory hashes unchanged')
by_path={}; generation_files=[]; generation_dirs=[]; controls=[]
for name,row in inventory.items():
    p=pathlib.Path(row['path']); need(p.is_absolute() and '..' not in p.parts and str(p)==row['path'],'canonical inventory path')
    need(str(p) not in by_path,'unique inventory physical-path key'); by_path[str(p)]=row
    if p==B or B in p.parents:
        expected='generation'+('/'+str(p.relative_to(B)) if p!=B else '')
        (generation_files if row['kind']=='file' else generation_dirs).append(row)
    else:
        expected='controls/'+str(p).lstrip('/'); controls.append(row)
    need(name==expected and row['kind'] in ('file','directory'),'exact member mapping')
    need(set(row)==set('path kind mode uid gid dev ino nlink size mtime_ns ctime_ns'.split())|({'sha256'} if row['kind']=='file' else set()),'closed inventory row fields')
    need(all(type(row[k]) is int and row[k]>=0 for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')),'typed physical inventory identity')
    need(stat.S_ISREG(row['mode']) and row['nlink']==1 if row['kind']=='file' else stat.S_ISDIR(row['mode']),'regular single-link file or directory')
    if row['kind']=='file': need(type(row['sha256']) is str and len(row['sha256'])==64 and all(c in '0123456789abcdef' for c in row['sha256']),'inventory file digest shape')
need((len(generation_files),len(generation_dirs),sum(r['size'] for r in generation_files))==(12441,721,97433822),'failed-generation full physical census preserved in inventory')
need(len(controls)==230 and all(r['kind']=='file' for r in controls),'230 external control members')
for p,h in pins.items(): need(p in by_path and by_path[p].get('sha256')==h,'worker pin covered by archive inventory '+p)
need(by_path[str(H/'worker.py')]['sha256']==checked[str(H/'worker.py')],'executed worker source included in archive')
need(manifest['source_before_sha256']=='a7debe5c5dd6c16bbbd344cb089bb72ce6bd52c17e6045a00dec6a70964f0f4e','exact failed Preparation source preserved')
need(manifest['successful_markers']==692 and manifest['original_partial_reuse']==577 and manifest['fresh_compiles']==115 and manifest['outer_session']==48634 and manifest['outer_exit_code']==1,'failed generation exact marker and terminal observations')
need(manifest['whole_generation_preserved'] is True and manifest['originals_unchanged'] is True and manifest['single_gzip_envelope_crc_size_eof_checked'] is True and manifest['tar_end_zero_padding_bytes']==4096,'reviewed worker completed full readback and stable inventory')
need(manifest['fresh_absence_claimed_by_worker'] is False and manifest['kernel_executed'] is False and manifest['usable_as_origin'] is False,'worker does not claim fresh absence or proof origin')
archivepath=F/'whole-failed-generation.tar.gz'
if args.root_final:
    digest,nbytes=raw(archivepath,'5e44d5f4d1eeaa14181cc6585461eb986d7c61d19b8c96b182c11a3211194ca3',False)
else:
    digest,nbytes=manifest['archive']['sha256'],manifest['archive']['bytes'];need(archivepath.stat().st_size==nbytes==49276239,'metadata-only exact compressed archive stat size; no content read')
need(manifest['archive']==root['archive']=={'path':str(archivepath),'sha256':digest,'bytes':nbytes} and nbytes==49276239,'exact compressed archive digest/size joins; physical hashing only in root-final mode')
need(all(receipt['outputs'][p]==checked[p] for p in receipt['outputs']if p!=str(archivepath))and receipt['outputs'][str(archivepath)]==digest,'receipt binds three hashed metadata outputs and exact archive digest')
if args.root_final:need(checked[str(archivepath)]==digest,'final independent reviewer actually hashed complete compressed archive')
need(root['archive_independently_decoded_by_root'] is False,'root decoder scope accurately retained')

failedpath=E/'persistent-string-promotion-gate-materialization-root-launch-v8/guard-tool-terminal-collection.json'
failed=doc(failedpath,'643ff19e23a3d5dbabba2bb15e5cba1459640848de09fa627b0acbc22be7968c')
need(failed['session_id']==48634 and failed['tool_result']['exit_code']==1,'failed proof terminal remains failure')
failroot=doc(C/'persistent-string-promotion-v7-failure-root-metadata-disposition-v1.json','e7b5515cdc1ea5c249836999ed8c10b3c02cf55eefa6d3b31980f94989ba9834')
metadata=doc(E/'persistent-string-promotion-generation7-failure-independent-v1/receipt-metadata.json','fcbf1cfbb9194f9a900d04a0fbcfbd31232913d6e1a65cf24466372f9d0ac478')
need(len(metadata['rows'])==118 and len(metadata['declared_input_refs'])==956 and len(metadata['declared_raw_evidence_refs'])==589,'all 118 failed-generation command receipts and declarations retained')
derived_inputs={};derived_evidence={};receipt_status={}
for row in metadata['rows']:
    descriptor=row['retained_receipt']; original=row['receipt']['path']
    need(failroot['retained_copies'][original]['path']==descriptor['path'] and failroot['retained_copies'][original]['sha256']==descriptor['sha256']==row['receipt']['sha256'],'root retained receipt join')
    rr=doc(descriptor['path'],descriptor['sha256'])
    need(rr['inputs']==row['inputs'] and rr['leader']==row['leader'] and rr['status']==row['status'] and rr['exit_code']==row['exit_code'],'retained receipt metadata equality')
    need(by_path[original]['sha256']==descriptor['sha256'],'original receipt covered by archive inventory')
    for p,h in rr['inputs'].items():
        need(p not in derived_inputs or derived_inputs[p]==h,'no contradictory failed input digest');derived_inputs[p]=h
    ev={str(pathlib.Path(original).parent/k):v for k,v in rr['evidence_files'].items()}
    need(ev==row['evidence_files'],'raw evidence declaration reconstruction')
    for p,h in ev.items():
        need(p not in derived_evidence or derived_evidence[p]==h,'no contradictory raw evidence digest');derived_evidence[p]=h
    receipt_status[rr['status']]=receipt_status.get(rr['status'],0)+1
need(derived_inputs==metadata['declared_input_refs'] and derived_evidence==metadata['declared_raw_evidence_refs'],'exact 956 input and 589 raw evidence union')
need(receipt_status=={'command_passed_not_proof_accepted':117,'command_failed':1},'117 successful commands plus one compiler syntax failure remain unaccepted proof')
for kind,mapping in [('failed input',derived_inputs),('failed raw evidence',derived_evidence)]:
    for p,h in mapping.items(): need(by_path[p]['sha256']==h and pins[p]==h,'complete archive coverage '+kind+' '+p)
history=doc(manifest['retained_history']['path'],manifest['retained_history']['sha256'])
need(manifest['retained_history']['sha256']=='56566dd43f85e499d9bb44e37ea2f07f806629eff70ae96fed65fe7a0241b0cd','exact reviewed prior history support')
for d in (root,sourcepeer,rootsource,collection,out,recipe,receipt,request,pre,manifest,failed,failroot,metadata):flags(d)

raw(__file__)
details={
 'schema':'persistent_string_promotion_generation7_preservation_independent_actual_details_v1',
 'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'reviewer':'v11_source_resume_independent_reviewer_executed_by_root','blocking_findings':[],
 'independently_decoded_archive':False,'independently_hashed_complete_compressed_archive':args.root_final,'independent_reviewer_source_executed_by_root':args.root_final,'metadata_only_mode':args.metadata_only,
 'failed_native_payloads_rehashed_by_this_review':False,'current_live_absence_observed_by_this_review':False,
 'scope':('Metadata-only preliminary review; no archive bytes read and no canonical peer issued. 'if args.metadata_only else'Independently authored reviewer executed by root; complete compressed archive digest independently recomputed. ')+ 'Strict unchanged raw returns with exact all-token shell encoding and argv equality, source bindings, retained receipt/resources, complete before/after inventories,118receipt/956input/589raw coverage. Full member/content/metadata decode is evidenced by the exact reviewed worker successful receipt/manifest. This reviewer never decodes archives or replays native payload reads. Root separately hashed all3218 actual runner inputs.',
 'actual_session':87576,'raw_chunks':['c4b467','8c90a4','9565ee'],'terminal_exit_code':0,
 'raw_samples':118,'elapsed_seconds':receipt['elapsed_seconds'],'peak_group_rss_bytes':peak,'minimum_headroom_bytes':min(heads),
 'archive':manifest['archive'],'archive_member_count':len(inventory),'generation_files':len(generation_files),'generation_directories':len(generation_dirs),'external_control_members':len(controls),
 'source_review':ref(sourcepeerpath),'root_actual_review':ref(rootpath),'separate_terminal_resource_review':ref(childpath),'actual_input_declarations':3218,
 'new_leader':receipt['leader'],'new_task_control_rows':anc[:-1],'excluded_persistent_service_row':anc[-1],
 'required_next_history_groups':704,'required_next_control_count':68,
 'check_count':len(checks),'checks':checks,'checked_files':dict(sorted(checked.items())),
 'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False}
detailspath=OWN/('metadata-only-details-v2.json'if args.metadata_only else'details.json');write(detailspath,details)
if args.metadata_only:
    print(json.dumps({'status':'metadata_checks_passed_pending_root_compressed_hash','checks':len(checks),'details':ref(detailspath),'archive_file_opened':False,'canonical_peer_issued':False,'full_port_complete':False},sort_keys=True));raise SystemExit(0)
peer={
 'schema':'persistent_string_promotion_later_failure_preservation_review_v7',
 'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'reviewer':'v11_source_resume_independent_reviewer_executed_by_root','failed_collection':ref(failedpath),
 'preservation_collections':[ref(collpath)],'whole_generation_manifest':ref(manifestpath),
 'checked_files':dict(sorted(checked.items())),'blocking_findings':[],
 'whole_generation_preserved':True,'originals_unchanged':True,'usable_as_origin':False,
 'proof_acceptance':False,'full_port_complete':False}
need(len(peer)==13,'exact canonical v7 thirteen-field interface')
write(OWN/'review.json',peer)
canonical=C/'persistent-string-promotion-generation7-preservation-independent-actual-review-v1.json'
write(canonical,peer)
print(json.dumps({'status':'passed','checks':len(checks),'canonical':ref(canonical),'details':ref(detailspath),'checked_files':len(peer['checked_files']),'independently_decoded_archive':False,'full_port_complete':False},sort_keys=True))
