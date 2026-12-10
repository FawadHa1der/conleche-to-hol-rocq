"""Pure retained-resource and byte-stream checks. No filesystem, process or operational entrypoint."""
import datetime
import hashlib
import math
from pathlib import PurePosixPath

GIB=2**30
MEMORY_KEYS=set('utc host_total_bytes host_available_bytes cgroups effective_headroom_bytes scope'.split())
RECEIPT_KEYS=set('schema started_utc command cwd runner_sha256 full_port_complete proof_acceptance scope policy status exit_code failure executable inputs expected_outputs minimum_headroom_bytes sampled_peak_group_rss_bytes leader outputs finished_utc elapsed_seconds children_peak_rss_kib children_peak_scope evidence_files'.split())
REQUEST_KEYS=set('schema started_utc command cwd runner_sha256 full_port_complete proof_acceptance scope policy status exit_code failure executable inputs expected_outputs'.split())

def need(value,message):
    if not value:raise ValueError(message)

def integer(value,minimum=0):
    need(type(value) is int and value>=minimum,'integer');return value

def number(value):
    need(type(value) in (int,float) and math.isfinite(value) and value>=0,'finite nonnegative number');return value

def utc(value):
    need(type(value) is str,'UTC string');parsed=datetime.datetime.fromisoformat(value)
    need(parsed.utcoffset()==datetime.timedelta(0),'UTC offset');return parsed

def same(a,b):
    if type(a) is not type(b):return False
    if type(a) is dict:return a.keys()==b.keys() and all(same(a[k],b[k]) for k in a)
    if type(a) is list:return len(a)==len(b) and all(same(x,y) for x,y in zip(a,b))
    return a==b

def memory(value):
    need(type(value) is dict and set(value)==MEMORY_KEYS,'memory shape')
    utc(value['utc']);integer(value['host_total_bytes'],1);head=integer(value['host_available_bytes'])
    need(head<=value['host_total_bytes'],'host available exceeds total')
    rows=value['cgroups'];need(type(rows) is list and rows,'visible cgroups required');paths=[]
    for row in rows:
        need(type(row) is dict and set(row)=={'path','usage_bytes','limits_bytes','events'},'cgroup shape')
        path=row['path'];need(type(path) is str and path.startswith('/') and str(PurePosixPath(path))==path and '..' not in PurePosixPath(path).parts,'canonical cgroup label')
        paths.append(path);usage=integer(row['usage_bytes'])
        need(type(row['limits_bytes']) is dict and set(row['limits_bytes'])=={'memory.max','memory.high'},'limit shape')
        for limit in row['limits_bytes'].values():
            if limit is not None:head=min(head,max(0,integer(limit)-usage))
        need(type(row['events']) is dict and all(type(k) is str for k in row['events']),'event shape')
        for count in row['events'].values():integer(count)
    need(len(paths)==len(set(paths)),'duplicate cgroup path')
    need(integer(value['effective_headroom_bytes'])==head,'headroom recomputation')
    need(value['scope']=='visible cgroup v2 ancestors; host ancestors outside namespace are unobservable','memory scope')
    return head,paths

def member(value,group=None):
    need(type(value) is dict and set(value)=={'pid','pgrp','ppid','start_ticks','rss_bytes','state'},'member shape')
    for key in ('pid','pgrp','start_ticks'):integer(value[key],1)
    integer(value['ppid']);rss=integer(value['rss_bytes'])
    need(type(value['state']) is str and len(value['state'])==1 and value['state'] in 'RSDZTWtXxKWPI','member state')
    need(group is None or value['pgrp']==group,'escaped process group')
    return rss

def validate_resources(receipt,request,admission,samples,final):
    need(type(receipt) is dict and set(receipt)==RECEIPT_KEYS,'success receipt shape')
    need(type(request) is dict and set(request)==REQUEST_KEYS,'request shape')
    need(type(receipt['schema']) is int and receipt['schema']==1,'receipt schema')
    need(receipt['proof_acceptance'] is receipt['full_port_complete'] is False,'receipt acceptance')
    need(type(receipt['exit_code']) is int and receipt['exit_code']==0 and receipt['status']=='command_passed_not_proof_accepted' and receipt['failure'] is None,'successful receipt')
    need(request['status']=='not_started' and request['exit_code'] is request['failure'] is None,'initial request status')
    for key in REQUEST_KEYS-{'status','exit_code','failure'}:need(same(request[key],receipt[key]),'request/receipt '+key)
    policy={'timeout_seconds':600,'rss_cap_bytes':2*GIB,'reserve_bytes':7*GIB,'sampling_seconds':0.1,
        'admission':'headroom >= RSS cap + reserve','live':'headroom >= reserve; summed process-group RSS <= cap',
        'warning':'sampling is not an allocation reservation or hard cgroup limit'}
    need(type(receipt['policy']) is dict and set(receipt['policy'])==set(policy),'policy shape')
    for key,value in policy.items():
        actual=receipt['policy'][key]
        need((type(actual) in (int,float) and not isinstance(actual,bool) and actual==value) if type(value) in (int,float) else actual==value,'policy '+key)
    start=utc(receipt['started_utc']);end=utc(receipt['finished_utc']);need(start<=end,'receipt chronology')
    elapsed=number(receipt['elapsed_seconds']);integer(receipt['children_peak_rss_kib'])
    need(receipt['children_peak_scope']=='Linux cumulative child rusage for this runner process','rusage scope')
    member(receipt['leader']);group=receipt['leader']['pid'];need(receipt['leader']['pgrp']==group,'leader group')
    first,paths=memory(admission);last,last_paths=memory(final);need(paths==last_paths,'cgroup ancestry changed')
    need(first>=9*GIB,'admission headroom')
    need(start<=utc(admission['utc'])<=utc(final['utc'])<=end,'memory chronology')
    for before,after in zip(admission['cgroups'],final['cgroups']):
        for counter in ('oom','oom_kill'):need(after['events'].get(counter,0)<=before['events'].get(counter,0),'OOM counter increased')
    need(type(samples) is list,'samples list');peak=0;minimum=first;previous=0;previous_time=utc(admission['utc'])
    for sample in samples:
        need(type(sample) is dict and set(sample)=={'memory','members','elapsed_seconds'},'sample shape')
        measured=number(sample['elapsed_seconds']);need(previous<=measured<=elapsed and measured<=600,'sample time');previous=measured
        head,seen_paths=memory(sample['memory']);need(paths==seen_paths,'sample cgroup ancestry changed')
        instant=utc(sample['memory']['utc']);need(previous_time<=instant<=utc(final['utc']),'sample UTC chronology');previous_time=instant
        need(head>=7*GIB,'sample reserve');minimum=min(minimum,head)
        rows=sample['members'];need(type(rows) is list,'member list')
        rss=sum(member(row,group) for row in rows);need(len({r['pid'] for r in rows})==len(rows),'duplicate sample PID')
        need(rss<=2*GIB,'sample group RSS');peak=max(peak,rss)
    need(integer(receipt['minimum_headroom_bytes'])==minimum,'receipt minimum differs')
    need(integer(receipt['sampled_peak_group_rss_bytes'])==peak,'receipt sampled peak differs')
    return {'sample_count':len(samples),'minimum_effective_headroom_bytes':minimum,'maximum_sampled_group_rss_bytes':peak,
        'final_effective_headroom_bytes':last,'elapsed_seconds':elapsed,'final_memory_in_receipt_minimum':False,
        'hard_cgroup_reservation_claimed':False,'proof_acceptance':False,'full_port_complete':False}

def verify_streams(archive_chunks,part_chunks,expected_archive,expected_parts):
    """Caller supplies only authorized binary chunk iterators; no path is opened here."""
    need(type(expected_archive) is dict and set(expected_archive)=={'bytes','sha256'},'archive descriptor')
    total=integer(expected_archive['bytes'],1)
    def sha_text(value):need(type(value) is str and len(value)==64 and all(c in '0123456789abcdef' for c in value),'SHA256')
    sha_text(expected_archive['sha256'])
    need(type(expected_parts) is list and expected_parts and type(part_chunks) is list and len(part_chunks)==len(expected_parts),'part count')
    def consume(chunks,combined=None):
        h=hashlib.sha256();size=0
        for chunk in chunks:
            need(type(chunk) is bytes and len(chunk)<=2**20,'bounded binary chunk')
            h.update(chunk);size+=len(chunk)
            if combined is not None:combined.update(chunk)
        return {'bytes':size,'sha256':h.hexdigest()}
    whole=consume(archive_chunks);need(same(whole,expected_archive),'actual whole differs')
    combined=hashlib.sha256();parts=[]
    for index,(chunks,expected) in enumerate(zip(part_chunks,expected_parts)):
        need(type(expected) is dict and set(expected)=={'index','bytes','sha256'} and integer(expected['index'])==index,'ordered part descriptor')
        integer(expected['bytes'],1);sha_text(expected['sha256'])
        actual=consume(chunks,combined);need(same(actual,{k:expected[k] for k in ('bytes','sha256')}),'actual part differs');parts.append({'index':index,**actual})
    need(sum(p['bytes'] for p in parts)==total and combined.hexdigest()==whole['sha256'],'ordered concatenation differs')
    return {'whole':whole,'parts':parts,'concatenation':{'bytes':total,'sha256':combined.hexdigest(),'materialized_combined_copy':False},
        'archive_parser_executed':False,'proof_acceptance':False,'full_port_complete':False}
