"""Independent audit receipt/map review, without replaying origin payload scans."""
from pathlib import Path
import datetime, hashlib, json, math, re

ROOT=Path('/workspace/conleche-to-hol-rocq');C=ROOT/'verification/cloud'
B=Path('/workspace/.proof-native/worker-count-decision-prefix1713-v2')
E=C/'evidence/failed-main-prefix1713-preparation-independent-v2'
A=C/'evidence/failed-main-prefix1713-preparation-audit-launch-v2'
REPORT=C/'evidence/failed-main-prefix1713-preparation-audit-v2'
NAMES=('request.json','origin-spec.json','runtime-environment.json','origin-info.json','source-plan.json','origin-index.json','copy-manifest.json','preflight.json')
CHECKED={}
def need(v,m):
    if not v:raise RuntimeError(m)
def parse(raw):
    def pairs(rows):
        d={}
        for k,v in rows:need(k not in d,'duplicate JSON key');d[k]=v
        return d
    def reject(v):raise RuntimeError('nonfinite JSON')
    def number(v):
        n=float(v);need(math.isfinite(n),'nonfinite number');return n
    return json.loads(raw,object_pairs_hook=pairs,parse_constant=reject,parse_float=number)
def raw(p,h=None):
    p=Path(p);need((p.is_relative_to(ROOT) and not str(p).endswith(('.tar.gz','.tar','.vo','.vos','.vok','.glob'))) or p in {B/n for n in NAMES},'only repository or eight exact controls')
    v=p.read_bytes();actual=hashlib.sha256(v).hexdigest()
    if h is not None:need(actual==h,'changed hash '+str(p))
    if str(p) in CHECKED:need(CHECKED[str(p)]==actual,'input changed '+str(p))
    CHECKED[str(p)]=actual;return v
def read(p,h=None):return parse(raw(p,h))
def sha(p):raw(p);return CHECKED[str(p)]
def false(d):need(d['proof_acceptance'] is False and d['full_port_complete'] is False,'false acceptance flags')
def uint(v):need(type(v) is int and v>=0,'unsigned primitive integer');return v
def stamp(v):
    d=datetime.datetime.fromisoformat(v.replace('Z','+00:00'));need(d.tzinfo is not None,'timestamp timezone');return d
def headroom(d):
    h=uint(d['host_available_bytes']);uint(d['host_total_bytes']);need(type(d['cgroups']) is list and d['cgroups'],'cgroup samples')
    for g in d['cgroups']:
        use=uint(g['usage_bytes']);need(set(g['limits_bytes'])=={'memory.max','memory.high'},'memory limit fields')
        for v in g['limits_bytes'].values():
            if v is not None:h=min(h,max(0,uint(v)-use))
        for v in g['events'].values():uint(v)
    need(d['effective_headroom_bytes']==h and type(d['effective_headroom_bytes']) is int,'headroom arithmetic');return h

controls=read(E/'controls-review.json','489090448132a22889b062697aef0d1cb07e1d205dbeeb4dd41ac8daf330af15')
for p,h in controls['checked_files'].items():raw(p,h)
actual={n:read(B/n,controls['control_hashes'][n]) for n in NAMES}
request=actual['request.json'];preflight=actual['preflight.json'];info=actual['origin-info.json']
wrapper_review=read(C/'failed-main-prefix1713-preparation-audit-wrapper-independent-source-review-v1.json','ed3f12b66d98ed88291e8a5e0cf13cf9842416a535a65bb0cefc7ff9779704db')
need(wrapper_review['source_review_passed'] is True and wrapper_review['proof_tools_executed'] is False,'wrapper source clearance')
for p,h in wrapper_review['checked_files'].items():raw(p,h)
raw(C/'evidence/launch-prefix1713-preparation-audit-actual-v2.py','e470e9a81c2c18160830b932a2a7fe8033555debf376a588053f9c23bed14844')
raw(C/'evidence/launch-hol-remaining100-actual-v5.py','0a4aa21c75c20a38c235bb9a3f2c2a5040aa862b3bc5899db0352e049a8eaef7')
launch=read(A/'preflight.json','ac03c46a644078dc50beb87e467f8c7e75c9f3374bda4ee4cc1df3a47b39fc81')
need(launch['root_serial_slot_assigned'] is True and headroom(launch['memory'])>=9*2**30 and launch['disk_free_bytes']>=4*2**30,'recorded root admission')
collection=read(A/'outer-session-collection.json','6e5e703b807e34c18692e17c8e334e4c10ba131076eb5a42034401bd2d7c8da0')
outcome=read(A/'outer-outcome.json','7b60ffdfcdffb63f3fdef8196a61923f4a3e54d207ce9391fbda5424ab5e3c71')
root_observation=read(A/'root-terminal-observation.json','d955956ed14f9bb52737534b411d6d4b4f68334a1afd505caea66cba75c18249')
need(type(collection['session_id']) is int and collection['session_id']==38403 and type(collection['tool_result']['exit_code']) is int and collection['tool_result']['exit_code']==0,'audit terminal collection')
need(parse(collection['tool_result']['output'])==outcome and type(outcome['outer_exit_code']) is int and outcome['outer_exit_code']==0 and outcome['runner_status']=='command_passed_not_proof_accepted','audit outcome linkage')
RAW=A/'raw-audit-attempt'
receipt=read(RAW/'receipt.json','72d48284d17ebdcebaae00bbccba3539213595cc1e450adec74407b1745e4d5c')
initial=read(RAW/'request.json')
need(outcome['receipt_sha256']==CHECKED[str(RAW/'receipt.json')],'collected receipt anchor')
need(receipt['status']=='command_passed_not_proof_accepted' and type(receipt['exit_code']) is int and receipt['exit_code']==0 and receipt['failure'] is None and not any(k in receipt for k in ('stop_action','emergency_stop')),'audit success receipt')
need(receipt['command']==['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','-I','-B',str(C/'evidence/verify-prefix1713-preparation-actual-v2.py')] and receipt['cwd']==str(ROOT),'exact frozen audit worker command')
need(receipt['executable']=={'path':receipt['command'][0],'sha256':'fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'} and receipt['runner_sha256']=='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6','audit runner and interpreter')
need(receipt['inputs']==launch['checked_inputs'],'audited exact launch input set')
expected_outputs=[str(REPORT/n) for n in ('verified-metadata.json','verified-artifacts.json','report.json')]
need(receipt['expected_outputs']==expected_outputs and set(receipt['outputs'])==set(expected_outputs),'all three bounded audit outputs')
for p,h in receipt['outputs'].items():raw(p,h)
need(initial['status']=='not_started' and initial['exit_code'] is None and initial['failure'] is None,'audit initial status')
for key in ('command','cwd','executable','inputs','expected_outputs','policy','runner_sha256','started_utc'):
    need(initial[key]==receipt[key],'audit request/receipt shared fields')
need(set(receipt['evidence_files'])=={'request.json','admission.json','command.log','samples.jsonl','final-memory.json'},'audit five raw success files')
for n,h in receipt['evidence_files'].items():raw(RAW/n,h)
for d in (launch,collection,outcome,receipt,initial,root_observation):false(d)
report=read(REPORT/'report.json','1cf33d2f110430fd7257fdc4921979f92277ff672cf3c34b065a9eac10fc1cf9')
need(parse(raw(RAW/'command.log'))=={'path':str(REPORT/'report.json'),'sha256':CHECKED[str(REPORT/'report.json')]},'worker printed report linkage')
need(report['schema']=='failed_main_prefix1713_complete_preparation_audit_v2' and report['status']=='complete_preparation_verified_no_kernel_execution' and report['build']==str(B),'full audit report identity')
need(report['request_sha256']==controls['control_hashes']['request.json'] and report['preflight_sha256']==controls['control_hashes']['preflight.json'] and report['environment_sha256']==request['environment_sha256'] and report['producer_sha256']==request['producer_sha256'] and report['common_sha256']==request['common_sha256'],'report exact control/source anchors')
need(type(report['module_count']) is int and report['module_count']==1713 and report['boundary']==preflight['boundary'],'audited full closed boundary')
need(report['complete_origin_reconstruction_copy_lineages_and_snapshot_membership_checked'] is True and type(report['actual_dependency_compiler_or_kernel_commands']) is int and report['actual_dependency_compiler_or_kernel_commands']==0 and report['usable_as_origin'] is False,'bounded preparation-only report')
false(report)
maps={}
for role,basename,count in [('verified_metadata','verified-metadata.json',39669),('verified_artifacts','verified-artifacts.json',22021)]:
    ref=report[role];need(ref=={'path':str(REPORT/basename),'sha256':receipt['outputs'][str(REPORT/basename)]},'map report/receipt binding')
    value=read(ref['path'],ref['sha256']);need(type(value) is dict and len(value)==count,'exact map count')
    need(all(type(p) is str and Path(p).is_absolute() and type(h) is str and re.fullmatch('[0-9a-f]{64}',h) for p,h in value.items()),'map entry form')
    maps[role]=value
meta=maps['verified_metadata'];art=maps['verified_artifacts']
need(report['metadata_count']==len(meta) and type(report['metadata_count']) is int and report['artifact_count']==len(art) and type(report['artifact_count']) is int,'declared map cardinalities')
need(all(meta.get(p)==h for p,h in info['metadata'].items()) and all(art.get(p)==h for p,h in info['artifacts'].items()),'all reconstructed origin anchors retained')
need(all(meta.get(row['snapshot'])==row['sha256'] for row in actual['origin-index.json'].values()),'all 18973 prepared snapshot anchors retained')
for name,row in info['modules'].items():
    need(art.get(str(B/(name+'.v')))==row['source_sha256'] and art.get(str(B/(name+'.vo')))==row['object_sha256'],'all prepared source/object anchors retained')
    need(meta.get(str(B/'copies'/(name+'.json')))==actual['copy-manifest.json'][name],'all1713 exact copy-record anchors retained')
for name,h in controls['control_hashes'].items():need(meta.get(str(B/name))==h,'all eight prepared controls retained')
need(all(meta[p]==art[p] for p in set(meta)&set(art)),'overlapping metadata/artifact anchors agree')
policy=receipt['policy'];need(policy['rss_cap_bytes']==2*2**30 and policy['timeout_seconds']==1800 and policy['reserve_bytes']==7*2**30 and policy['sampling_seconds']==0.1,'same audit limits')
admission=read(RAW/'admission.json');final=read(RAW/'final-memory.json');minimum=headroom(admission);need(minimum>=9*2**30,'audit admission')
leader=receipt['leader'];need(type(leader['pid']) is int and leader['pid']>0 and leader['pid']==leader['pgrp'],'audit group leader')
peak=0;previous=0;count=0
for line in raw(RAW/'samples.jsonl').splitlines():
    sample=parse(line);t=sample['elapsed_seconds'];need(type(t) in (int,float) and math.isfinite(t) and previous<=t<=1800,'audit sample time');previous=t;minimum=min(minimum,headroom(sample['memory']));rss=0;pids=set()
    for member in sample['members']:
        pid=uint(member['pid']);need(pid>0 and pid not in pids and member['pgrp']==leader['pgrp'],'audit sampled group membership');pids.add(pid);rss+=uint(member['rss_bytes'])
        if pid==leader['pid']:need(member['start_ticks']==leader['start_ticks'],'sampled exact leader')
    peak=max(peak,rss);count+=1
need(peak==receipt['sampled_peak_group_rss_bytes']<=2*2**30 and minimum==receipt['minimum_headroom_bytes']>=7*2**30 and previous<=receipt['elapsed_seconds']<=1800,'audit sampled aggregates')
headroom(final);need([g['path'] for g in final['cgroups']]==[g['path'] for g in admission['cgroups']],'audit cgroup paths')
for first,last in zip(admission['cgroups'],final['cgroups']):
    for name in ('oom','oom_kill'):need(last['events'].get(name,0)<=first['events'].get(name,0),'no audit OOM increase')
absence=read(A/'post-terminal-group-absence.json','2881379afdcc275c5ccca248af3c56ab4fc73c66599ca24dc806605228d2dfba')
need(absence['leader']==leader and absence['receipt']=={'path':outcome['attempt']+'/receipt.json','sha256':CHECKED[str(RAW/'receipt.json')]} and absence['members']==[] and absence['errors']==[] and absence['disappeared']==[],'audit final absence')
need(absence['groups']==sorted(set(launch['groups']['groups'])|{leader['pgrp']}) and len(absence['groups'])==81,'all81 groups')
for scan in (launch['groups'],absence):
    need(scan['members']==[] and scan['errors']==[] and scan['disappeared']==[] and scan['observations'],'complete saved scan')
    seen=set()
    for row in scan['observations']:
        need(set(row)=={'pid','pgrp','start_ticks','state','raw_stat'},'exact saved scan fields')
        text=row['raw_stat'];head,separator,tail=text.rstrip('\n').rpartition(') ');rawpid,opening,_=head.partition(' (');fields=tail.split(' ')
        need(separator and opening and rawpid==str(row['pid']) and len(fields)>=50 and fields[0] in 'RSDZTtXxKWPI' and len(fields[0])==1 and all(re.fullmatch('-?[0-9]+',v) for v in fields[1:]),'strict raw Linux stat')
        need(type(row['pid']) is int and row['pid']>0 and type(row['pgrp']) is int and row['pgrp']>=0 and type(row['start_ticks']) is int and row['start_ticks']>=0 and int(fields[1])>=0 and int(fields[3])>=0 and row['pid'] not in seen and row['pgrp']==int(fields[2]) and row['start_ticks']==int(fields[19]) and row['state']==fields[0] and row['pgrp'] not in scan['groups'],'exact saved scan equality/absence')
        seen.add(row['pid'])
need(len(absence['observations'])==181,'181 raw final observations');false(absence)
chronology=[report['recorded_utc'],receipt['finished_utc'],outcome['finished_utc'],collection['recorded_utc'],absence['started_utc'],absence['finished_utc']]
need([stamp(x) for x in chronology]==sorted(stamp(x) for x in chronology),'audit/report/terminal chronology')
for p,h in list(CHECKED.items()):raw(p,h)
result={'schema':'failed_main_prefix1713_completed_preparation_independent_audit_checks_v2','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status':'complete_preparation_evidence_verified_pending_root_execute_recipe','checked_files':CHECKED,'checked_input_count':len(CHECKED),
    'actual_control_files_read':8,'audited_metadata_anchors':len(meta),'audited_artifact_anchors':len(art),
    'origin_metadata_descriptors':len(info['metadata']),'origin_artifact_descriptors':len(info['artifacts']),
    'new_sources':1713,'new_objects':1713,'new_copy_records':1713,'new_snapshot_descriptors':18973,
    'preparation_session_id':28530,'audit_session_id':38403,'both_collected_outer_exit_codes':0,
    'audit_elapsed_seconds':receipt['elapsed_seconds'],'audit_peak_rss_bytes':peak,'audit_minimum_headroom_bytes':minimum,'audit_resource_samples_checked':count,
    'audit_group_count':81,'final_raw_process_rows_checked':181,
    'complete_object_origin_and_snapshot_byte_validation_attributed_to':'Root-executed pinned80b91110 worker, unchanged commonV3.verify_prepared, and collected frozenlinux_job receipt72d48284; reviewer independently checks controls, report maps, terminal/raw receipts and resource/process observations.',
    'full_origin_or_object_or_toolchain_payload_replayed_by_reviewer':False,'actual_dependency_compiler_or_kernel_commands':0,
    'new_kernel_certificate':False,'concrete_execute_recipe_reviewed':False,'execution_authorized':False,'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False}
with (E/'complete-audit-review.json').open('x') as stream:json.dump(result,stream,indent=2,sort_keys=True);stream.write('\n')
print(json.dumps({k:v for k,v in result.items() if k!='checked_files'},sort_keys=True))
