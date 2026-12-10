"""Finite authorized actual metadata/byte-hash review. No archive decode or job execution."""
import base64,datetime,hashlib,json,math,os,re,shlex,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
D=E/'hol-completed-audit-preservation-actual-independent-v1'
PREFIXES=('hol-completed-audit-failure-preservation','hol-completed-audit-portable')
ROOT_PINS=('6a9fa9f85d1953e90524498af6b124cf49811c410359de929563ed844b7a3d80','ac4eeae93fce0edb4a8ea73ad5b674cf4989d588ac4a8060e9a32c3706503ef9')
SESSIONS=(52489,11972);COUNTS=(824,19)
RUNNER_SHA='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'
WHOLE_SHA='3e62f0f380a44b589d97eaeda668bc93a43680ea64d670eb77d7d5ddd169aa05'
PYTHON='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
PYTHON_SHA='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'
STAT=('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')
phase='initial';allowed={};observed={};parsed=set();checks=[]
def need(value,message):
    if not value:raise AssertionError(message)
def same(a,b):
    if type(a)is not type(b):return False
    if type(a)is dict:return a.keys()==b.keys()and all(same(a[k],b[k])for k in a)
    if type(a)is list:return len(a)==len(b)and all(same(x,y)for x,y in zip(a,b))
    return a==b
def strict(raw):
    def pairs(items):
        d={}
        for k,v in items:need(k not in d,'duplicate JSON key');d[k]=v
        return d
    def constant(s):raise ValueError('nonfinite JSON constant')
    def floating(s):
        v=float(s);need(math.isfinite(v),'nonfinite number');return v
    return json.loads(raw,object_pairs_hook=pairs,parse_constant=constant,parse_float=floating)
def timestamp(s):
    need(type(s)is str,'timestamp text');d=datetime.datetime.fromisoformat(s);need(d.utcoffset()==datetime.timedelta(0),'UTC');return d
def flags(v):need(v['proof_acceptance']is False and v['full_port_complete']is False,'proof flags false')
def add(path,digest=None):
    p=Path(path);need(p.is_absolute()and str(p)==str(path)and '..'not in p.parts,'canonical whitelist path')
    need(all(x!='.env'and not x.endswith('.env')for x in p.parts),'environment excluded')
    if digest is not None:need(type(digest)is str and re.fullmatch('[0-9a-f]{64}',digest),'digest syntax')
    if str(p)in allowed:need(digest is None or allowed[str(p)]in(None,digest),'conflicting finite pin')
    if str(p)not in allowed or digest is not None:allowed[str(p)]=digest
def identity(s):return {k:getattr(s,'st_'+k)for k in STAT}
def hash_file(path):
    p=Path(path);need(str(p)in allowed,'file outside exact authorization');before=p.lstat()
    need(stat.S_ISREG(before.st_mode)and before.st_nlink==1 and p.resolve(strict=True)==p,'regular canonical single-link file')
    fd=os.open(p,os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK);digest=hashlib.sha256();count=0
    try:
        need(identity(os.fstat(fd))==identity(before),'opened descriptor identity')
        while block:=os.read(fd,1048576):digest.update(block);count+=len(block)
        need(identity(os.fstat(fd))==identity(before),'descriptor changed while hashing')
    finally:os.close(fd)
    need(identity(p.lstat())==identity(before),'path changed while hashing')
    value={'sha256':digest.hexdigest(),'bytes':count,'identity':identity(before)}
    need(count==before.st_size and(allowed[str(p)]is None or value['sha256']==allowed[str(p)]),'finite file hash differs '+str(p))
    observed[str(p)]=value;return value
def read_bytes(path):
    p=Path(path);need(str(p)in allowed,'metadata outside whitelist')
    need(not(p.name.endswith('.tar.gz')or '.tar.gz.part-'in p.name),'archive/part metadata decoding forbidden')
    item=observed.get(str(p))or hash_file(p);raw=p.read_bytes();need(hashlib.sha256(raw).hexdigest()==item['sha256'],'metadata changed');return raw
def read_json(path):
    parsed.add(str(path));return strict(read_bytes(path))
def pin_ref(ref):
    need(type(ref)is dict and set(ref)=={'path','sha256'},'closed reference');need(ref['path']in allowed,'reference outside whitelist')
    need((observed.get(ref['path'])or hash_file(ref['path']))['sha256']==ref['sha256'],'reference hash');return read_json(ref['path'])
def raw_identity(raw):
    need(type(raw)is str and '\x00'not in raw,'raw stat text');header,sep,tail=raw.rstrip('\n').rpartition(') ');pid,opening,_=header.partition(' (')
    need(sep and opening and re.fullmatch('[1-9][0-9]*',pid),'raw PID header');a=tail.split();need(len(a)>=50 and len(a[0])==1 and a[0]in'RSDZTtXxKWPI','raw process fields')
    need(all(re.fullmatch('-?[0-9]+',v)for v in a[1:]),'raw numeric stat');v={'pid':int(pid),'ppid':int(a[1]),'pgrp':int(a[2]),'session':int(a[3]),'start_ticks':int(a[19]),'state':a[0]}
    need(all(v[k]>=0 for k in('ppid','pgrp','session','start_ticks')),'raw nonnegative identities');return v
def leader_key(v):
    need(set(v)=={'pid','pgrp','ppid','start_ticks','rss_bytes','state'},'leader fields')
    for k in('pid','pgrp','start_ticks'):need(type(v[k])is int and v[k]>0,'positive leader identity')
    for k in('ppid','rss_bytes'):need(type(v[k])is int and v[k]>=0,'leader metadata')
    need(v['pid']==v['pgrp']and v['state']in'RSDZTWtXxKWPI','leader process group');return(v['pid'],v['pgrp'],v['start_ticks'])
def absence(v,groups,pids,lo,hi):
    flags(v);need(len(v['leaders'])==len(v['groups'])==groups,'absence count')
    keys=[leader_key(x)for x in v['leaders']];need(len(set(keys))==groups,'distinct leaders')
    need(v['groups']==sorted(x['pgrp']for x in v['leaders'])and len(set(v['groups']))==groups,'complete group list')
    need(len(v['all_known_launcher_pids'])==pids and len(set(v['all_known_launcher_pids']))==pids,'known control PID count')
    need(all(type(x)is int and x>0 for x in v['all_known_launcher_pids']),'typed control PIDs')
    need(all(v[k]==[]for k in('members','errors','disappeared'))and v['observations'],'complete historical observation')
    seen=set()
    for row in v['observations']:
        raw=raw_identity(row['raw_stat']);need(row['pid']not in seen,'duplicate observed PID');seen.add(row['pid'])
        for k in row:
            if k!='raw_stat':need(k in raw and type(row[k])is type(raw[k])and row[k]==raw[k],'raw structured identity differs')
        need(raw['pgrp']not in v['groups']and raw['pid']not in v['all_known_launcher_pids'],'historical group/PID still present')
    need(lo<=timestamp(v['started_utc'])<=timestamp(v['finished_utc'])<=hi,'absence chronology')
    return set(keys),set(v['all_known_launcher_pids'])
def save(name,value):
    with(D/name).open('x')as f:json.dump(value,f,sort_keys=True,indent=2,allow_nan=False);f.write('\n')
def main():
    global phase
    roots=[]
    for prefix,digest in zip(PREFIXES,ROOT_PINS):
        p=E/(prefix+'-root-launch-v1/root-evidence-observation.json');add(p,digest);roots.append(read_json(p))
    need([len(r['checked_files'])for r in roots]==[843,39],'exact root finite maps')
    for root in roots:
        for p,digest in root['checked_files'].items():add(p,digest)
    extra_controls={
        'evidence/hol-completed-audit-failure-preservation-source-v1/launch-recipe.json':'788d47c9663fd9296daaa75315375033a2fd76e71cc3a46f41a91e3e10972281',
        'hol-completed-audit-failure-preservation-outer-root-disposition-v1.json':'29a80d9da6da4baae6fbae154d50c7f516e822e405379ff889fe668593d18b9f',
        'evidence/hol-completed-audit-failure-preservation-outer-source-v1/outer-command-template.json':'d72afc04b29798b98e7a90b14f0bf1c026f445baf357801a64133d9d73410f21',
        'evidence/hol-completed-audit-portable-source-v1/launcher.py':'a1a9dcd6ef01efa5da2b0b25c512cdbb4124c6a5f922f7f8c8f5f1ffae88df66',
        'evidence/hol-completed-audit-portable-source-v1/launch-recipe.json':'56f2934e28d10f3f3d17378f12a5f1d027712cdd1acc6187ed67e740e11c805f',
        'hol-completed-audit-portable-outer-root-disposition-v1.json':'94226380690770378b5f400f6271137aeda9b1171d883f0787e0c3672018586e',
        'evidence/hol-completed-audit-portable-source-v1/outer-command-template.json':'9c444305f459dbf3e962a50662cd340975e8d85e97b0ea19fae2bb11d89f1ded',
    }
    for rel,digest in extra_controls.items():add(C/rel,digest)
    for prefix in PREFIXES:
        for name in('exact-tool-launch-request.json','tool-start.json','tool-terminal-collection.json','root-source-review.json','post-terminal-absence.json'):
            add(E/(prefix+'-root-launch-v1')/name)
        for name in('outer-outcome.json','runner-combined-output.bin','input-observations.json','fresh-absence.json','runner-start.json','resources.json','launch-start.json'):
            add(E/(prefix+'-outer-v1')/name)
    receipts=[]
    for root in roots:
        add(root['receipt']['path'],root['receipt']['sha256']);receipt=read_json(root['receipt']['path']);receipts.append(receipt)
        job=Path(root['receipt']['path']).parent
        need(set(receipt['evidence_files'])=={'request.json','admission.json','final-memory.json','command.log','samples.jsonl'},'finite runner evidence list')
        for name,digest in receipt['evidence_files'].items():add(job/name,digest)
    phase='streaming exact finite whitelist hashes'
    for p in sorted(allowed):hash_file(p)
    phase='actual tool, transcript, receipt and runtime metadata checks'
    jobs=[];prior_post=None;prior_pids=None
    for i,(prefix,root,receipt,session,count)in enumerate(zip(PREFIXES,roots,receipts,SESSIONS,COUNTS)):
        rd=E/(prefix+'-root-launch-v1');od=E/(prefix+'-outer-v1');job=Path(root['receipt']['path']).parent
        start=read_json(rd/'tool-start.json');terminal=read_json(rd/'tool-terminal-collection.json');request=read_json(rd/'exact-tool-launch-request.json')
        outcome=read_json(od/'outer-outcome.json');launch=read_json(od/'launch-start.json');runner_start=read_json(od/'runner-start.json')
        for v in(root,start,terminal,outcome,launch,runner_start,receipt):flags(v)
        need(root['session_id']==session and root['actual_command_count']==1 and root['actual_tool_exit_code']==0,'root actual census')
        need(start['tool']=='exec_command'and start['tool_result']['session_id']==session and start['tool_result']['output']=='','actual start identity')
        need(same(start['arguments'],request)and same(terminal['original_start'],start),'exact initial tool request preserved')
        need(terminal['tool']=='write_stdin'and terminal['session_id']==terminal['arguments']['session_id']==session,'actual collection identity')
        need(terminal['tool_result']['exit_code']==0 and type(terminal['tool_result']['exit_code'])is int and terminal['tool_result']['chunk_id'],'actual collected exit')
        need(same(strict(terminal['tool_result']['output']),outcome),'complete exact terminal JSON outcome')
        need(outcome['outer_exit_code']==outcome['runner_exit_code']==0 and outcome['error']is None and outcome['receipt_refs']==[root['receipt']],'successful outer exact receipt')
        need(outcome['all_command_receipts_listed']is True and outcome['unrecorded_child_group_identity']is False and outcome['direct_tool_terminal_collected']is False and outcome['root_terminal_verification']is None,'honest outer collection scope')
        combined=read_bytes(od/'runner-combined-output.bin');env=outcome['runner_combined_output']
        need(set(env)=={'path','exists','byte_count','sha256','encoding','data'}and env['path']==str(od/'runner-combined-output.bin')and env['exists']is True and env['encoding']=='base64','full transcript descriptor')
        need(base64.b64decode(env['data'],validate=True)==combined and type(env['byte_count'])is int and env['byte_count']==len(combined)and env['sha256']==hashlib.sha256(combined).hexdigest(),'full transcript byte equality')
        summary=strict(combined);need(summary=={'attempt':str(job),'status':receipt['status'],'failure':None},'runner terminal summary')
        recipe=pin_ref(outcome['recipe']);source=outcome['source'];pin_ref(outcome['root_disposition']);disposition=read_json(outcome['root_disposition']['path'])
        need(source['path']in observed and observed[source['path']]['sha256']==source['sha256'],'outer actual source pin')
        expected_source=('23de548f64a0c72a82923ef34e791357dee60995846510821363dfa67e56e584','a1a9dcd6ef01efa5da2b0b25c512cdbb4124c6a5f922f7f8c8f5f1ffae88df66')[i]
        need(source['sha256']==expected_source,'reviewed outer source used')
        template=read_json(Path(source['path']).parent/'outer-command-template.json');argv=template['argv'][:];need(argv[-1]=='ROOT_DISPOSITION_SHA256','single argv placeholder');argv[-1]=outcome['root_disposition']['sha256']
        need(shlex.split(request['cmd'])==argv and request['workdir']==str(R),'exact reviewed outer invocation')
        need(launch['command_argv']==recipe['runner_command_argv']and launch['source']==source and launch['recipe']==outcome['recipe']and launch['root_disposition']==outcome['root_disposition'],'exact launch controls')
        need(receipt['schema']==1 and type(receipt['schema'])is int and receipt['runner_sha256']==RUNNER_SHA and receipt['scope']=='command execution evidence only','receipt origin')
        need(receipt['exit_code']==0 and type(receipt['exit_code'])is int and receipt['status']=='command_passed_not_proof_accepted'and receipt['failure']is None,'receipt completed success')
        need(receipt['command']==recipe['worker_command_argv']and same(receipt['inputs'],recipe['exact_input_sha256'])and len(receipt['inputs'])==count,'exact executed worker and input map')
        need(receipt['expected_outputs']==recipe['expected_output_paths']and set(receipt['outputs'])==set(receipt['expected_outputs']),'complete outputs')
        for p,digest in {**receipt['inputs'],**receipt['outputs']}.items():need(observed[p]['sha256']==digest,'receipt bytes match')
        need(receipt['executable']=={'path':PYTHON,'sha256':PYTHON_SHA},'selected executable recorded; binary not read')
        policy=receipt['policy'];need(policy['rss_cap_bytes']==2*2**30 and policy['reserve_bytes']==7*2**30 and policy['timeout_seconds']==180 and policy['sampling_seconds']==0.1,'fixed runtime policy')
        need('--lock'in launch['command_argv']and launch['command_argv'][launch['command_argv'].index('--lock')+1]=='/workspace/.proof-linux/proof.lock','exact shared lock argv without opening lock')
        began=timestamp(outcome['started_utc']);ended=timestamp(outcome['finished_utc']);collected=timestamp(terminal['recorded_utc']);issued=timestamp(disposition['issued_utc'])
        need(0<=(began-issued).total_seconds()<=120 and began<=timestamp(receipt['started_utc'])<=timestamp(receipt['finished_utc'])<=ended<=collected<=timestamp(root['recorded_utc']),'actual chronology')
        flags(disposition);need(all(disposition[k]is True for k in('source_review_passed','one_shot','serial_slot_assigned','no_intervening_actual_jobs_since_pinned_absence'))and disposition['blocking_findings']==[],'actual root disposition')
        review=read_json(rd/'root-source-review.json');flags(review);need(review['source_review_passed']is True and review['blocking_findings']==[] and review['execution_authorization']is False,'static source review separate')
        for record in(launch,runner_start):
            identity_record=record['launcher_process_identity']if record is launch else record['runner_process_identity'];raw=raw_identity(identity_record['raw_stat'])
            for k,v in identity_record.items():
                if k!='raw_stat':need(v==raw['ppid'if k=='parent_pid'else k],'retained control process identity')
        need(launch['launcher_pid']==outcome['launcher_pid']==runner_start['launcher_pid'] and runner_start['runner_pid']==outcome['runner_pid']==receipt['leader']['ppid'],'control/leader PID chain')
        input_rows=read_json(od/'input-observations.json');need(set(input_rows)==set(receipt['inputs']),'full outer input observations')
        for p,item in input_rows.items():need(item['path']==p and item['kind']=='file'and item['sha256']==receipt['inputs'][p],'outer input bytes')
        fresh=read_json(od/'fresh-absence.json');fresh_keys,fresh_pids=absence(fresh,231+i,10+2*i,began,timestamp(runner_start['dispatch_started_utc']))
        if prior_post is not None:need(fresh_keys==prior_post and fresh_pids==prior_pids,'second job retains complete preceding boundary')
        post=read_json(rd/'post-terminal-absence.json');post_keys,post_pids=absence(post,232+i,12+2*i,collected,timestamp(root['recorded_utc']))
        need(post_keys==fresh_keys|{leader_key(receipt['leader'])}and post_pids==fresh_pids|{outcome['launcher_pid'],outcome['runner_pid']},'complete added command/control boundary')
        need(set(root['all_known_launcher_pids'])==post_pids and root['fresh_absence']['sha256']==observed[str(rd/'post-terminal-absence.json')]['sha256'],'root historical absence pin')
        prior_post,prior_pids=post_keys,post_pids
        resources=read_json(od/'resources.json');flags(resources);need(resources['minimum_headroom_bytes']==9*2**30 and resources['minimum_free_disk_bytes']==2*2**30 and resources['memory']['effective_headroom_bytes']>=9*2**30 and resources['disk_free_bytes']>=2*2**30,'recorded outer resource admission')
        request_record=read_json(job/'request.json');need(request_record['command']==receipt['command']and request_record['inputs']==receipt['inputs']and request_record['policy']==policy and request_record['status']=='not_started'and request_record['exit_code']is None,'runner initial request')
        admission=read_json(job/'admission.json');final_memory=read_json(job/'final-memory.json');need(admission['effective_headroom_bytes']>=9*2**30,'runner recorded admission')
        samples=[strict(line)for line in read_bytes(job/'samples.jsonl').splitlines()];need(samples,'complete sample records');peak=0;minimum=admission['effective_headroom_bytes'];elapsed=-1
        for sample in samples:
            need(elapsed<=sample['elapsed_seconds']<=180,'sample chronology/timeout');elapsed=sample['elapsed_seconds']
            rss=sum(m['rss_bytes']for m in sample['members']);peak=max(peak,rss);minimum=min(minimum,sample['memory']['effective_headroom_bytes'])
            need(rss<=2*2**30 and sample['memory']['effective_headroom_bytes']>=7*2**30,'recorded sampled resource policy')
        need(peak==receipt['sampled_peak_group_rss_bytes']and minimum==receipt['minimum_headroom_bytes']and receipt['elapsed_seconds']<=180,'receipt resource summaries')
        jobs.append({'session_id':session,'receipt':root['receipt'],'tool_collection':{'path':str(rd/'tool-terminal-collection.json'),'sha256':observed[str(rd/'tool-terminal-collection.json')]['sha256']},'outer_source':source,'recipe':outcome['recipe'],'command_input_count':count,'output_count':len(receipt['outputs']),'samples':len(samples),'peak_group_rss_bytes':peak,'minimum_headroom_bytes':minimum,'complete_transcript_bytes':len(combined),'historical_post_groups':len(post_keys),'historical_post_control_pids':len(post_pids),'historical_observations':len(post['observations'])})
    phase='failed generation preservation and actual independent archive report'
    preserved=E/'hol-completed-audit-failure-preserved-v1';portable=E/'hol-completed-audit-portable-parts-v1'
    before=read_json(preserved/'inventory-before.json');after=read_json(preserved/'inventory-after.json');need(same(before,after)and len(before)==829,'exact unchanged829 inventory')
    need(sum(v['kind']=='file'for v in before.values())==824 and sum(v['kind']=='directory'for v in before.values())==5 and sum(v['size']for v in before.values()if v['kind']=='file')==584901048,'retained inventory census')
    for item in before.values():
        if item['kind']=='file':need(item['path']in observed and item['sha256']==observed[item['path']]['sha256'],'preserved file path already in finite whitelist and still exact')
    original=read_json(E/'hol-completed-audit-failed-observation-v1/inventory.json');need(len(original)==819 and all(same(before[k],v)for k,v in original.items()),'all original819 entries preserved verbatim')
    manifest=read_json(preserved/'archive-manifest.json');flags(manifest);need(manifest['members']==829 and manifest['original_members']==819 and manifest['outer_session']==82422 and manifest['outer_exit_code']==1 and manifest['auditor_reached']is False and manifest['accepted_HOL_replay_units_unchanged']==242 and manifest['original42729_terminal_still_lost']is True,'failed audit origin retained')
    need(manifest['inventory_before_sha256']==manifest['inventory_after_sha256']==observed[str(preserved/'inventory-before.json')]['sha256'],'before/after pins')
    whole=preserved/'whole-failed-audit-generation.tar.gz';need(observed[str(whole)]['sha256']==WHOLE_SHA and observed[str(whole)]['bytes']==132759064,'actual whole bytes hash')
    validation=read_json(portable/'independent-verification.json');parts=read_json(portable/'parts-manifest.json');flags(validation);flags(parts)
    need(same(validation['archive_before'],validation['archive_after'])and validation['archive_before']['sha256']==WHOLE_SHA and validation['archive_before']['size']==132759064,'actual validator whole identity before/after')
    need(validation['tar']=={'file_bytes':584901048,'last_payload_end':586442752,'members':829}and validation['gzip_inflated_bytes']==586444800 and validation['terminal_zero_padding_bytes']==2048,'full actual tar/gzip report')
    for k in('single_gzip_crc_size_eof_and_no_trailing_member','every_tar_member_kind_metadata_and_payload_verified','original_archive_unchanged'):need(validation[k]is True,'actual validator success fact')
    for k in('archive_extracted','kernel_executed','original_member_paths_opened','usable_as_origin'):need(validation[k]is False,'actual validator bounded scope')
    need(parts['original_archive']==manifest['archive']and parts['part_ceiling_bytes']==64*2**20 and parts['verification']=={'name':'independent-verification.json','sha256':observed[str(portable/'independent-verification.json')]['sha256']},'parts bound to whole and actual report')
    sizes=(50331648,50331648,32095768);need(len(parts['parts'])==3,'exact3 portable parts');combined=hashlib.sha256();total=0
    for i,item in enumerate(parts['parts']):
        p=portable/('whole-failed-audit-generation.tar.gz.part-'+str(i).zfill(3));need(item['index']==i and type(item['index'])is int and item['name']==p.name and item['bytes']==sizes[i]and observed[str(p)]['bytes']==sizes[i]and observed[str(p)]['sha256']==item['sha256'],'ordered part bytes/pins')
        with p.open('rb')as stream:
            while block:=stream.read(1048576):combined.update(block);total+=len(block)
        need(hash_file(p)['sha256']==item['sha256'],'part unchanged after concatenation read')
    need(total==132759064 and combined.hexdigest()==WHOLE_SHA and parts['concatenation']=={'bytes':total,'sha256':WHOLE_SHA,'materialized_combined_copy':False},'independent byte-only concatenation matches whole')
    need(hash_file(whole)['sha256']==WHOLE_SHA,'whole unchanged after review')
    phase='freezing successful bounded review results'
    report={'schema':'hol_completed_audit_preservation_actual_independent_checks_v1','status':'finite_actual_metadata_and_byte_hashes_verified','root_finite_maps':[843,39],'checked_file_count':len(observed),'checked_file_bytes':sum(v['bytes']for v in observed.values()),'jobs':jobs,'failed_audit_session':82422,'original_preserved_members':819,'archive_members':829,'archive_files':824,'archive_directories':5,'archive_file_bytes':584901048,'actual_guarded_validator_session':11972,'actual_guarded_validator_report_inflated_bytes':586444800,'actual_guarded_validator_report_padding':2048,'whole_archive_sha256':WHOLE_SHA,'whole_archive_bytes':132759064,'parts':parts['parts'],'byte_only_reconcatenation':{'bytes':total,'sha256':combined.hexdigest()},'final_historical_group_count':233,'final_historical_control_pid_count':14,'checked_files':{p:v['sha256']for p,v in sorted(observed.items())},'parsed_metadata_files':sorted(parsed),'actual_archive_decoding_performed_by_this_review':False,'archive_extracted':False,'proof_kernel_or_compiler_executed':False,'actual_job_reexecuted':False,'current_process_resource_or_lock_access':False,'ordinary42729_terminal_recovered':False,'accepted_HOL_replay_units_unchanged':242,'root_preservation_acceptance_issued':False,'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False}
    save('actual-check-results.json',report);save('byte-hash-observations.json',observed)
    print(json.dumps({k:report[k]for k in('status','checked_file_count','checked_file_bytes','archive_members','whole_archive_bytes','final_historical_group_count','final_historical_control_pid_count','actual_archive_decoding_performed_by_this_review')}))
if __name__=='__main__':
    try:main()
    except BaseException as error:
        save('failed-review-attempt2.json',{'phase':phase,'exception_type':type(error).__name__,'message':str(error),'checked_file_count':len(observed),'actual_archive_decode':False,'proof_acceptance':False,'full_port_complete':False})
        raise
