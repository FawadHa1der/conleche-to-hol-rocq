#!/usr/bin/env python3
"""Finite actual-evidence review; no subprocess, process scan, or archive decode."""
import ast, datetime, hashlib, json, math, os, pathlib, shlex, stat
R=pathlib.Path('/workspace/conleche-to-hol-rocq')
C=R/'verification/cloud'; E=C/'evidence'
H=E/'persistent-string-promotion-generation6-preservation-source-v1'
RH=E/'persistent-string-promotion-generation6-preservation-root-source-v1'
O=E/'persistent-string-promotion-generation6-preservation-actual-v1'
F=E/'persistent-string-promotion-failure-v6'
B=pathlib.Path('/workspace/.proof-native/linux-persistent-string-promotion-v6')
OWN=pathlib.Path(__file__).parent
checks=[]; checked={}
def need(ok,label):
    if not ok: raise AssertionError(label)
    checks.append(label)
def sha(data): return hashlib.sha256(data).hexdigest()
def identity(s): return tuple(getattr(s,'st_'+k) for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns'))
def raw(p, expected=None, retain=True):
    p=pathlib.Path(p); before=p.lstat()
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

rootpath=C/'persistent-string-promotion-generation6-preservation-root-actual-review-v1.json'
root=doc(rootpath,'563ecd8e55fd038c4b3a535178bfd225ee84935c0b84e14fc14518a9e7fed92c')
sourcepeerpath=C/'persistent-string-promotion-generation6-preservation-independent-source-review-v1.json'
sourcepeer=doc(sourcepeerpath,'6a533671b624a4287781e84ec79969e2cca897282e38d5131a78b8bf7af30a8d')
rootsourcepath=C/'persistent-string-promotion-generation6-preservation-root-source-review-v1.json'
rootsource=doc(rootsourcepath,'2fdd390351b860e35b6fcb18d60b4d067cec0199f0689e95ac4ebf684d12c813')
worker=raw(H/'worker.py','c084bc4c351a5d40c9636f7d4819e43b936b464b4877ae0b4e8420fe01de9b28').decode()
raw(RH/'launch.py','9c7dc30503b2294c900311c09adae3b6e265e5482366f98ef24536bdea11849d')
recipe=doc(H/'launch-recipe.json','19da67073ad42495ca5d6ffd0618a20ce43ff9a0828510d0e8cf559e3814893c')
template=doc(RH/'command-template.json','622cc4058f5355dd5b8b78c948b1cc53b4c0366ec7fb554c48aa49f9b0e71edf')
need(sourcepeer['source_review_passed'] is True and sourcepeer['blocking_findings']==[],'independent reviewed worker/source')
pinexpr=next(n.value for n in ast.parse(worker).body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='PINS' for t in n.targets))
need(isinstance(pinexpr,ast.DictComp) and len(pinexpr.generators)==1,'reviewed PINS path conversion comprehension')
pins=ast.literal_eval(pinexpr.generators[0].iter.func.value)
need(len(pins)==3112,'3112 reviewed worker pins')

collpath=O/'tool-terminal-collection.json'
collection=doc(collpath,'5b45a79f193e9004ea888d973f28757480c5c4839f92c9636e9c4083f3fa22dd')
out=doc(O/'outer-outcome.json','ffdda52095399e6ba76d46381c79c619f9a99cb8c807b08cd2f3640d549d2552')
validatorpath=E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py'
validator=raw(validatorpath,'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3').decode()
names={'require','canon','same','strict_json','integer','utc','no_acceptance','validate_collection'}
nodes=[n for n in ast.parse(validator).body if isinstance(n,ast.FunctionDef) and n.name in names]
need({n.name for n in nodes}==names,'exact eight pure terminal-validator definitions')
# Only the expected collection schema is specialized. The declared template's
# default-separator stdout encoding replaces canon; no timing/session relaxation.
class Schema(ast.NodeTransformer):
    def visit_Constant(self,n):
        return ast.copy_location(ast.Constant('promotion_generation6_preservation_actual_tool_terminal_collection_v1'),n) if n.value=='hol_remaining100_completed_audit_actual_tool_terminal_collection_v1' else n
module=Schema().visit(ast.Module(body=nodes,type_ignores=[])); ast.fix_missing_locations(module)
ns={'json':json,'math':math,'datetime':datetime,'shlex':shlex,'ROOT':str(R)}
exec(compile(module,'<pure strict timed validator>','exec'),ns)
ns['canon']=lambda d:json.dumps(d,sort_keys=True,allow_nan=False)
argv=list(template['argv']); need(len(argv)==9 and argv[-1] is None and argv[-2]==str(rootsourcepath),'exact source-template null review slot')
argv[-1]=checked[str(rootsourcepath)]
ns['validate_collection'](collection,argv,out)
need(collection['session_id']==20696 and len(collection['collections'])==2,'actual session20696 and two polls')
calls=[collection['start'],*collection['collections']]
need([x['tool_result']['chunk_id'] for x in calls]==['b61bf2','656fe3','27611d'],'exact three raw chunks')
for call,name in zip(calls,['tool-start-return.json','tool-poll001-return.json','tool-poll002-return.json']):
    need(doc(O/name)==call,'retained wrapper equals collection '+name)
need(out['outer_exit_code']==0 and out['status']==out['runner_status']=='command_passed_not_proof_accepted','actual successful preservation terminal')
need(out['command_argv']==recipe['worker_command_argv'],'exact seven-argument worker command')

attempt={}
for original,descriptor in root['retained_attempt_files'].items():
    p=pathlib.Path(descriptor['path']); need(p.parent==O/'retained-attempt' and pathlib.Path(original).parent==pathlib.Path(out['attempt']),'retained attempt path closure')
    attempt[p.name]=raw(p,descriptor['sha256'])
need(set(attempt)=={'receipt.json','request.json','admission.json','command.log','final-memory.json','samples.jsonl'},'exact six retained attempt files')
receipt=strict(attempt['receipt.json']); request=strict(attempt['request.json'])
need(sha(attempt['receipt.json'])==out['receipt_sha256']=='0f256052649ed82032bb07b883967eb8b310b474523e5e067f21b7c6ca9f0524','receipt bound by actual stdout')
need(receipt['status']=='command_passed_not_proof_accepted' and receipt['exit_code']==0 and receipt['failure'] is None,'worker successful receipt')
need(receipt['command']==out['command_argv'] and receipt['cwd']==str(R),'receipt command and cwd')
for k,v in receipt['evidence_files'].items(): need(sha(attempt[k])==v,'receipt raw evidence '+k)
for k in ('command','cwd','executable','inputs','expected_outputs','policy','runner_sha256','started_utc'):
    need(request[k]==receipt[k],'request/receipt equality '+k)
need(receipt['runner_sha256']=='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6','reviewed linux_job runner')
need(len(receipt['inputs'])==3153 and all(receipt['inputs'].get(p)==h for p,h in recipe['exact_input_sha256'].items()),'3114 recipe pins included in 3153 actual input declarations')
need(all(root['checked_files'].get(p)==h for p,h in receipt['inputs'].items()),'root independently hashed all 3153 actual inputs')
need(receipt['expected_outputs']==recipe['expected_output_paths'] and set(receipt['outputs'])==set(recipe['expected_output_paths']),'exact four output closure')
for k,v in recipe['policy'].items():
    if k!='lock': need(receipt['policy'][k]==v,'runtime resource policy '+k)
need(0<receipt['elapsed_seconds']<600 and receipt['elapsed_seconds']==13.043344972997147,'bounded actual elapsed')
need(receipt['leader']=={'pgrp':138483,'pid':138483,'ppid':138480,'rss_bytes':0,'start_ticks':5099898,'state':'R'},'exact preservation leader')
need(instant(out['started_utc'])<=instant(receipt['started_utc'])<=instant(receipt['finished_utc'])<=instant(out['finished_utc']),'receipt enclosed by actual outer timestamps')

pre=doc(O/'preflight.json','6eabe54c105d830fd88178a73e10e519441bd600e4777de27ae3d64e5237e26e')
start=doc(O/'launch-start.json','bdc58b894832848ac164950afb4c1b5b41f61e43a7a5ee5b16a0e0f47c451f98')
absence=doc(O/'group-absence.json')
need(absence==pre['group_absence'] and absence['members']==[] and absence['errors']==[],'recorded launch group absence complete')
need(pre['root_serial_slot_assigned'] is True and pre['policy']==recipe['policy'] and pre['command_argv']==receipt['command'],'root admission and exact policy')
need(len(pre['required_absent_pids'])==47 and len(absence['groups'])==582,'prior history 582 groups/47 controls checked at launch')
need(pre['disk_free_bytes']>=2*1024**3 and pre['memory']['effective_headroom_bytes']>=9*1024**3,'recorded admission disk and memory')
anc=pre['launcher_observed_ancestry']
need([r['pid'] for r in anc]==[138480,138479,138478,138476,599] and [r['ppid'] for r in anc]==[138479,138478,138476,599,0],'full actual launcher ancestry')
for row in anc:
    tail=row['raw_stat'][row['raw_stat'].rfind(')')+2:].split()
    need(int(row['raw_stat'].split(' ',1)[0])==row['pid'] and tail[0]==row['state'] and int(tail[1])==row['ppid'] and int(tail[2])==row['pgrp'] and int(tail[19])==row['start_ticks'],'raw ancestry identity '+str(row['pid']))
need(root['new_control_rows']==anc[:-1] and root['new_worker_leader']==receipt['leader'],'root exact four controls; persistent service excluded')
need(root['required_next_history_groups']==583 and root['required_next_control_count']==51,'recorded next history vectors')

samples=[strict(x) for x in attempt['samples.jsonl'].splitlines() if x]
need(len(samples)==121,'121 retained raw resource samples')
elapsed=[x['elapsed_seconds'] for x in samples]
need(elapsed==sorted(elapsed) and 0<=elapsed[0]<=elapsed[-1]<=receipt['elapsed_seconds'],'resource chronology')
peak=max(sum(row['rss_bytes'] for row in x['members']) for x in samples)
heads=[x['memory']['effective_headroom_bytes'] for x in samples]
heads.extend(strict(attempt[k])['effective_headroom_bytes'] for k in ('admission.json','final-memory.json'))
need(peak==receipt['sampled_peak_group_rss_bytes']==121810944,'independent peak RSS aggregation')
need(min(heads)==receipt['minimum_headroom_bytes']==31885598720,'independent minimum headroom aggregation')
need(peak<2*1024**3 and min(heads)>=7*1024**3,'observed resource bounds respected')
for x in samples:
    instant(x['memory']['utc'])
    need(all(r['pgrp']==138483 for r in x['members']),'sample group membership')
    for cg in x['memory']['cgroups']:
        need(cg['events']['oom_kill']==0 and cg['events']['oom']==0,'sample no observed cgroup OOM')

manifestpath=F/'archive-manifest.json'
manifest=doc(manifestpath,'1647641bc519f4be7a0544749c975fff4cd7256b3ab09944b18cc924c9dcb5e2')
beforebytes=raw(F/'inventory-before.json','c2925efbdbc722610888d2b6001c92476c16ecff19bc7a54e7e93e13c01630e2')
afterbytes=raw(F/'inventory-after.json','c2925efbdbc722610888d2b6001c92476c16ecff19bc7a54e7e93e13c01630e2')
need(beforebytes==afterbytes,'byte-identical before/after inventories')
inventory=strict(beforebytes)
need(len(inventory)==manifest['members']==13343,'complete 13343-member inventory')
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
need((len(generation_files),len(generation_dirs),sum(r['size'] for r in generation_files))==(12411,718,99063667),'failed-generation full physical census preserved in inventory')
need(len(controls)==214 and all(r['kind']=='file' for r in controls),'214 external control members')
for p,h in pins.items(): need(p in by_path and by_path[p].get('sha256')==h,'worker pin covered by archive inventory '+p)
need(by_path[str(H/'worker.py')]['sha256']==checked[str(H/'worker.py')],'executed worker source included in archive')
need(manifest['source_before_sha256']=='51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d','current Pool source preserved')
need(manifest['successful_markers']==689 and manifest['original_partial_reuse']==577 and manifest['fresh_compiles']==112 and manifest['outer_session']==70628 and manifest['outer_exit_code']==1,'failed generation exact marker and terminal observations')
need(manifest['whole_generation_preserved'] is True and manifest['originals_unchanged'] is True and manifest['single_gzip_envelope_crc_size_eof_checked'] is True and manifest['tar_end_zero_padding_bytes']==2560,'reviewed worker completed full readback and stable inventory')
need(manifest['fresh_absence_claimed_by_worker'] is False and manifest['kernel_executed'] is False and manifest['usable_as_origin'] is False,'worker does not claim fresh absence or proof origin')
archivepath=F/'whole-failed-generation.tar.gz'
digest,nbytes=raw(archivepath,'4ff6cd1dfdd2616712baccdf905d72029bbcadb97155f1ec2265d909668feb19',False)
need(manifest['archive']==root['archive']=={'path':str(archivepath),'sha256':digest,'bytes':nbytes} and nbytes==47944859,'independent full compressed-archive digest and size')
need(all(receipt['outputs'][p]==checked[p] for p in receipt['outputs']),'receipt binds all four physically checked outputs')
need(root['archive_independently_decoded_by_root'] is False,'root decoder scope accurately retained')

failedpath=E/'persistent-string-promotion-gate-materialization-root-launch-v6/guard-tool-terminal-collection.json'
failed=doc(failedpath,'e4be7f068e6f13bebb742edfb900c18d36864eeca0fbd31e780c1d93cde9c3ab')
need(failed['session_id']==70628 and failed['tool_result']['exit_code']==1,'failed proof terminal remains failure')
failroot=doc(C/'persistent-string-promotion-v6-failure-root-metadata-disposition-v1.json','d73d4192bf085996e2a7603ac35bc06857aff9b5b3d211620fc50724f60cab37')
metadata=doc(E/'persistent-string-promotion-generation6-failure-independent-v1/receipt-metadata.json','3602383bc7721b259da62c1399feee220661f0729cb69c2d157fa0a95e7d4b09')
need(len(metadata['rows'])==115 and len(metadata['declared_input_refs'])==951 and len(metadata['declared_raw_evidence_refs'])==574,'all 115 failed-generation command receipts and declarations retained')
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
need(derived_inputs==metadata['declared_input_refs'] and derived_evidence==metadata['declared_raw_evidence_refs'],'exact 951 input and 574 raw evidence union')
need(receipt_status=={'command_passed_not_proof_accepted':114,'resource_stopped':1},'114 successful commands plus one timed stop remain unaccepted proof')
for kind,mapping in [('failed input',derived_inputs),('failed raw evidence',derived_evidence)]:
    for p,h in mapping.items(): need(by_path[p]['sha256']==h and pins[p]==h,'complete archive coverage '+kind+' '+p)
history=doc(manifest['retained_history']['path'],manifest['retained_history']['sha256'])
need(manifest['retained_history']['sha256']=='73f6559974fd324808a39b9f75dd4e75b4dfb28eb815b9b6eab8c33eed70831a','exact reviewed prior history support')
for d in (root,sourcepeer,rootsource,collection,out,recipe,receipt,request,pre,manifest,failed,failroot,metadata):flags(d)

raw(__file__)
details={
 'schema':'persistent_string_promotion_generation6_preservation_independent_actual_details_v1',
 'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'reviewer':'held_draft_independent','blocking_findings':[],
 'independently_decoded_archive':False,'independently_hashed_complete_compressed_archive':True,
 'failed_native_payloads_rehashed_by_this_review':False,'current_live_absence_observed_by_this_review':False,
 'scope':'Independent timed full-terminal, source binding, retained receipt/resource evidence, complete before/after inventory metadata, 115 receipt/951 input/574 raw-evidence coverage, and full compressed archive digest. Complete member/content/metadata decode is evidenced by the exact independently source-reviewed worker successful receipt and manifest; this reviewer did not decode the archive or replay native payload input reads. Root separately physically hashed all 3153 runner inputs.',
 'actual_session':20696,'raw_chunks':['b61bf2','656fe3','27611d'],'terminal_exit_code':0,
 'raw_samples':121,'elapsed_seconds':receipt['elapsed_seconds'],'peak_group_rss_bytes':peak,'minimum_headroom_bytes':min(heads),
 'archive':manifest['archive'],'archive_member_count':len(inventory),'generation_files':len(generation_files),'generation_directories':len(generation_dirs),'external_control_members':len(controls),
 'source_review':ref(sourcepeerpath),'root_actual_review':ref(rootpath),'actual_input_declarations':3153,
 'new_leader':receipt['leader'],'new_task_control_rows':anc[:-1],'excluded_persistent_service_row':anc[-1],
 'required_next_history_groups':583,'required_next_control_count':51,
 'check_count':len(checks),'checks':checks,'checked_files':dict(sorted(checked.items())),
 'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False}
detailspath=OWN/'details.json';write(detailspath,details)
peer={
 'schema':'persistent_string_promotion_later_failure_preservation_review_v7',
 'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'reviewer':'held_draft_independent','failed_collection':ref(failedpath),
 'preservation_collections':[ref(collpath)],'whole_generation_manifest':ref(manifestpath),
 'checked_files':dict(sorted(checked.items())),'blocking_findings':[],
 'whole_generation_preserved':True,'originals_unchanged':True,'usable_as_origin':False,
 'proof_acceptance':False,'full_port_complete':False}
need(len(peer)==13,'exact canonical v7 thirteen-field interface')
write(OWN/'review.json',peer)
canonical=C/'persistent-string-promotion-generation6-preservation-independent-actual-review-v1.json'
write(canonical,peer)
print(json.dumps({'status':'passed','checks':len(checks),'canonical':ref(canonical),'details':ref(detailspath),'checked_files':len(peer['checked_files']),'independently_decoded_archive':False,'full_port_complete':False},sort_keys=True))
