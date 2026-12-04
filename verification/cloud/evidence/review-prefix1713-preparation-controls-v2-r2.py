"""Independent bounded metadata review; eight actual controls, no object walks."""
import collections
import datetime
import hashlib
import json
import math
from pathlib import Path
import re
import stat

ROOT = Path('/workspace/conleche-to-hol-rocq')
BASE = ROOT/'verification/cloud'
BUILD = Path('/workspace/.proof-native/worker-count-decision-prefix1713-v2')
TERMINAL = BASE/'evidence/failed-main-prefix1713-preparation-actual-v2'
OUT = BASE/'evidence/failed-main-prefix1713-preparation-independent-v2'
CONTROL_NAMES = ('request.json','origin-spec.json','runtime-environment.json','origin-info.json',
                 'source-plan.json','origin-index.json','copy-manifest.json','preflight.json')
CHECKED = {}
CONTROL_BYTES = {}


def need(value, message):
    if not value: raise RuntimeError(message)


def parse(raw):
    def pairs(rows):
        result = {}
        for key,value in rows:
            need(key not in result, 'duplicate key'); result[key]=value
        return result
    def nonfinite(value): raise RuntimeError('nonfinite JSON')
    def number(value):
        result=float(value);need(math.isfinite(result),'nonfinite number');return result
    return json.loads(raw,object_pairs_hook=pairs,parse_constant=nonfinite,parse_float=number)


def raw(path, expected=None):
    path=Path(path)
    need((path.is_relative_to(ROOT) and not str(path).endswith(('.tar.gz','.tar','.vo','.vos','.vok','.glob'))) or
         path in {BUILD/name for name in CONTROL_NAMES},'read outside repository or exact eight controls')
    value=path.read_bytes();digest=hashlib.sha256(value).hexdigest()
    if expected is not None:need(digest==expected,'changed anchor: '+str(path))
    if str(path) in CHECKED:need(CHECKED[str(path)]==digest,'input changed: '+str(path))
    CHECKED[str(path)]=digest
    return value


def read(path, expected=None):return parse(raw(path,expected))
def digest(path):raw(path);return CHECKED[str(path)]
def false(row):need(row['proof_acceptance'] is False and row['full_port_complete'] is False,'false flags')
def anchor(value):need(type(value) is str and re.fullmatch('[0-9a-f]{64}',value) is not None,'SHA256 form')
def uint(value):need(type(value) is int and value>=0,'nonnegative primitive integer');return value


recipe=read(BASE/'failed-main-prefix1713-preparation-launch-candidate-v2.json','09637735e469535121e814f809dd8d5b1537af2b1936e7b3e306d37d0bd49908')
execute=read(BASE/'failed-main-prefix1713-execute-launch-candidate-v2.json','2faa588b160086eb5036b2a87171c233233dd8594e0eccd320b5ad7d303d23cd')
root_observation=read(TERMINAL/'root-preparation-terminal-observation.json','79b65028c47933aedfae1e13ac37d6eecc4fdbfeff3113c09c5ee77aa7582a3d')
collection=read(TERMINAL/'outer-session-collection.json','6667d778dc6352c42e793e0f8a4d3d7ca409a765fee171e7e2e3046b447a69da')
outcome=read(TERMINAL/'outer-outcome.json','1fc2ef0efa7cf6a57f5d3fcc8180d8038fca877e11c17bb6c65a6e78376610a1')
need(type(collection['session_id']) is int and collection['session_id']==28530 and
     type(collection['tool_result']['exit_code']) is int and collection['tool_result']['exit_code']==0,'exact successful outer collection')
need(parse(collection['tool_result']['output'])==outcome and type(outcome['outer_exit_code']) is int and
     outcome['outer_exit_code']==0 and outcome['command_argv']==recipe['command_argv'],'collected exact guarded argv')
for row in (collection,outcome,root_observation):false(row)
need(collection['actual_proof_execution'] is False and outcome['actual_proof_execution'] is False and
     root_observation['actual_kernel_execution'] is False and root_observation['usable_as_origin'] is False,'no proof execution claim')
for name in CONTROL_NAMES:
    CONTROL_BYTES[name]=raw(BUILD/name,root_observation['outputs'][str(BUILD/name)])
controls={name:parse(value) for name,value in CONTROL_BYTES.items()}
need(set(root_observation['outputs'])==set(recipe['runner_expected_output_paths'])=={str(BUILD/n) for n in CONTROL_NAMES},'exact eight controls')
request=controls['request.json'];origin=controls['origin-spec.json'];environment=controls['runtime-environment.json']
info=controls['origin-info.json'];plan=controls['source-plan.json'];index=controls['origin-index.json']
copies=controls['copy-manifest.json'];preflight=controls['preflight.json']
request_sha='278153641309837694d78234fd1ddf05f44a6b18e1755cd66304db1534ad850e'
preflight_sha='041e4bea37285949b6b4683b678798f023bf6a320e6e8947fcf9b3d72757c022'
environment_sha='8c0d5b5c9e0c840e1db81fcf430e2f8370def70b0ff9e0e49f4fdad70a5013fa'
need(CHECKED[str(BUILD/'request.json')]==request_sha and CHECKED[str(BUILD/'preflight.json')]==preflight_sha and
     CHECKED[str(BUILD/'runtime-environment.json')]==environment_sha,'actual three anchors')
origin_source=read(recipe['origin_spec']['path'],recipe['origin_spec']['sha256'])
need(origin==origin_source and CHECKED[str(BUILD/'origin-spec.json')]==recipe['origin_spec']['sha256'],'exact copied origin')
producer=recipe['source_pins']['rocq_failed_main_prefix_v3.py'];common=recipe['source_pins']['rocq_failed_main_prefix_common_v3.py']
expected_request={'schema':'rocq_failed_main_prefix_request_v3','build':str(BUILD),'origin_spec':recipe['origin_spec'],
    'environment_sha256':environment_sha,'producer_sha256':producer,'common_sha256':common,
    'proof_acceptance':False,'full_port_complete':False,'usable_as_origin':False}
need(request==expected_request,'exact request semantics')
need(environment['schema']=='rocq_failed_main_prefix_environment_v3' and environment['build']==str(BUILD) and
     environment['prefix']==recipe['prefix'] and environment['common_sha256']==common and
     environment['runner_sha256']==recipe['outer_runner']['sha256'],'environment source identity')
need(environment['environment']==execute['expected_runtime_environment'] and len(environment['environment'])==12,'exact private runtime map')
need(environment['producer']=={'path':str(BASE/'rocq_failed_main_prefix_v3.py'),'sha256':producer} and
     environment['producer_interpreter']=={'path':recipe['python']['path'],'sha256':recipe['python']['sha256'],'isolated':True},'pinned producer/interpreter')
need(set(environment['tools'])=={'coqdep','coqchk'},'exact two future tool declarations')
for name,row in environment['tools'].items():
    path=recipe['prefix']+'/bin/'+name
    need(row=={'path':path,'resolved':path,'sha256':info['tool_sha256'][name],'format':'ELF','interpreter_chain':[]},'tool declaration coherence')
false(environment);need(environment['usable_as_origin'] is False,'environment not origin')
fullplan=read(BASE/'worker-count-decision-linux-dependencies-v2.json','d0c8604262c3186588dfef9c214d0a5d804f348a79125913946eefe08626c34e')
need(info['plan']==fullplan and info['subset_plan']==plan and info['boundary']==origin['boundary']==preflight['boundary'],'origin/plan/boundary metadata coherence')
order=origin['boundary']['completed'];selected=set(order)
need(len(order)==len(selected)==1713 and set(info['modules'])==set(plan['modules'])==set(copies)==selected,'complete prepared module metadata')
need(plan['schema']=='rocq_failed_main_prefix_source_plan_v3' and plan['order']==order and
     plan['targets']==origin['boundary']['frontier']==['SourceParallelWorkerStopAvailability'],'complete prepared frontier/order')
false(plan)
need(all(plan['modules'][name]==fullplan['modules'][name] for name in order),'unchanged subset source descriptors')
positions={name:i for i,name in enumerate(order)}
for name,row in info['modules'].items():
    need(row['source_sha256']==plan['modules'][name]['sha256'] and row['imports']==plan['modules'][name]['imports'],'source/import descriptors')
    anchor(row['object_sha256']);anchor(copies[name])
    need(all(dep in positions and positions[dep]<positions[name] for dep in row['imports']),'closed topological prefix')
    need((row['kind']=='reused_partial_certificate')==(name in origin['boundary']['reused']) and
         row['kind'] in ('compiled','reused_partial_certificate'),'original lineage classes')
kinds=dict(collections.Counter(row['kind'] for row in info['modules'].values()))
need(kinds=={'compiled':1444,'reused_partial_certificate':269},'exact historical lineage counts')
expected_index={}
for source,h in info['metadata'].items():
    anchor(h);p=Path(source);oldbuild=Path(info['build'])
    relative=Path('origin')/p.relative_to(oldbuild) if p.is_relative_to(oldbuild) else Path('external')/(hashlib.sha256(source.encode()).hexdigest()+'-'+p.name)
    expected_index[source]={'sha256':h,'snapshot':str(BUILD/'origin-evidence'/relative)}
need(index==expected_index and len(index)==18973 and len({row['snapshot'] for row in index.values()})==18973,'complete snapshot index descriptors')
need(preflight['schema']=='rocq_failed_main_prefix_preflight_v3' and preflight['status']=='prepared_no_kernel_execution' and
     preflight['producer_sha256']==producer and preflight['common_sha256']==common and
     preflight['request_sha256']==request_sha and preflight['origin_spec_sha256']==recipe['origin_spec']['sha256'] and
     preflight['environment_sha256']==environment_sha and preflight['module_count']==1713 and preflight['original_module_count']==1722,'preflight identity/counts')
need(preflight['control_sha256']=={n:CHECKED[str(BUILD/n)] for n in CONTROL_NAMES if n!='preflight.json'},'all seven preflight control hashes')
need(set(preflight['private_directories'])=={'runtime-home','runtime-tmp'},'two private directory declarations')
for name,row in preflight['private_directories'].items():
    need(set(row)=={'path','device','inode','mode','uid','gid','nlink'} and row['path']==str(BUILD/name),'private directory field/path')
    need(all(type(row[k]) is int and row[k]>=0 for k in ('device','inode','mode','uid','gid','nlink')) and
         stat.S_ISDIR(row['mode']) and stat.S_IMODE(row['mode'])==0o700,'private directory metadata shape')
false(preflight);need(preflight['usable_as_origin'] is False,'prepared prefix not usable origin')

RAW=TERMINAL/'raw-preparation-attempt'
receipt=read(RAW/'receipt.json',root_observation['receipt']['sha256'])
initial=read(RAW/'request.json')
need(receipt['status']=='command_passed_not_proof_accepted' and type(receipt['exit_code']) is int and receipt['exit_code']==0 and
     receipt['failure'] is None and not any(n in receipt for n in ('stop_action','emergency_stop')),'successful preparation receipt')
need(receipt['command']==recipe['producer_command_argv'] and receipt['cwd']==recipe['cwd'] and
     receipt['runner_sha256']==recipe['outer_runner']['sha256'],'receipt literal child')
need(receipt['executable']=={'path':recipe['python']['path'],'sha256':recipe['python']['sha256']},'receipt interpreter')
expected_inputs={**recipe['expected_input_sha256_except_self'],str(BASE/'failed-main-prefix1713-preparation-launch-candidate-v2.json'):'09637735e469535121e814f809dd8d5b1537af2b1936e7b3e306d37d0bd49908'}
need(receipt['inputs']==expected_inputs and receipt['expected_outputs']==recipe['runner_expected_output_paths'] and
     receipt['outputs']==root_observation['outputs'],'receipt complete bounded input/output hashes')
need(initial['status']=='not_started' and initial['exit_code'] is None and initial['failure'] is None,'receipt startup state')
for key in ('command','cwd','runner_sha256','policy','executable','inputs','expected_outputs','started_utc'):
    need(receipt[key]==initial[key],'startup/terminal equality: '+key)
need(set(receipt['evidence_files'])=={'request.json','admission.json','command.log','samples.jsonl','final-memory.json'},'five success raw files')
for name,h in receipt['evidence_files'].items():raw(RAW/name,h)
for name,h in root_observation['raw_files'].items():raw(RAW/name,h)
false(receipt);false(initial)
child_result=parse(raw(RAW/'command.log'))
need(child_result=={'status':'prepared_no_kernel_execution','build':str(BUILD),
    'request':{'path':str(BUILD/'request.json'),'sha256':request_sha},
    'preflight':{'path':str(BUILD/'preflight.json'),'sha256':preflight_sha},
    'proof_acceptance':False,'full_port_complete':False,'usable_as_origin':False},'child preparation result')
policy=receipt['policy']
need(policy['rss_cap_bytes']==2*2**30 and policy['timeout_seconds']==1800 and policy['reserve_bytes']==7*2**30 and
     policy['sampling_seconds']==0.1,'unchanged preparation resource policy')


def headroom(memory):
    limit=uint(memory['host_available_bytes']);uint(memory['host_total_bytes'])
    need(type(memory['cgroups']) is list and memory['cgroups'],'recorded cgroup ancestors')
    for group in memory['cgroups']:
        used=uint(group['usage_bytes'])
        need(set(group['limits_bytes'])=={'memory.max','memory.high'},'cgroup limit names')
        for value in group['limits_bytes'].values():
            if value is not None:limit=min(limit,max(0,uint(value)-used))
        for value in group['events'].values():uint(value)
    need(uint(memory['effective_headroom_bytes'])==limit,'headroom arithmetic')
    return limit


admission=read(RAW/'admission.json');final=read(RAW/'final-memory.json')
minimum=headroom(admission);need(minimum>=9*2**30,'preparation admission')
peak=0;previous=0;count=0;leader=receipt['leader']
need(type(leader['pid']) is int and leader['pid']>0 and leader['pid']==leader['pgrp'],'preparation leader')
for line in raw(RAW/'samples.jsonl').splitlines():
    row=parse(line);elapsed=row['elapsed_seconds'];need(type(elapsed) in (int,float) and math.isfinite(elapsed) and
        previous<=elapsed<=1800,'sample time bound');previous=elapsed;minimum=min(minimum,headroom(row['memory']));rss=0;pids=set()
    for member in row['members']:
        pid=uint(member['pid']);need(pid>0 and pid not in pids and member['pgrp']==leader['pgrp'],'sample group membership')
        pids.add(pid);rss+=uint(member['rss_bytes'])
        if pid==leader['pid']:need(member['start_ticks']==leader['start_ticks'],'sample leader identity')
    peak=max(peak,rss);count+=1
need(peak==receipt['sampled_peak_group_rss_bytes']==root_observation['peak_sampled_group_rss_bytes']<=2*2**30 and
     minimum==receipt['minimum_headroom_bytes']==root_observation['minimum_sampled_headroom_bytes']>=7*2**30 and
     previous<=receipt['elapsed_seconds']<=1800 and count==root_observation['sample_count']==3233,'sample aggregates/policy')
headroom(final)
need([g['path'] for g in final['cgroups']]==[g['path'] for g in admission['cgroups']],'stable cgroup paths')
for before,after in zip(admission['cgroups'],final['cgroups']):
    for name in ('oom','oom_kill'):need(after['events'].get(name,0)<=before['events'].get(name,0),'no recorded OOM increase')
absence=read(TERMINAL/'post-terminal-group-absence.json')
need(absence['leader']==leader and absence['receipt']==root_observation['receipt'] and absence['members']==[] and
     absence['errors']==[] and absence['disappeared']==[],'recorded preparation group absence')
need(len(absence['groups'])==len(set(absence['groups']))==80 and leader['pgrp'] in absence['groups'],'recorded group set')
pids=set()
for row in absence['observations']:
    text=row['raw_stat'];fields=text[text.rindex(')')+2:].split()
    need(set(row)=={'pid','state','pgrp','start_ticks','raw_stat'},'saved five-field scan schema')
    need(all(type(row[k]) is int and row[k]>0 for k in ('pid','pgrp','start_ticks')) and int(fields[1])>=0,
         'primitive scan identity and raw parent PID')
    need(row['pid']==int(text.split(' ',1)[0]) and row['state']==fields[0] and
         row['pgrp']==int(fields[2]) and row['start_ticks']==int(fields[19]),'raw absence row')
    need(row['pid'] not in pids and row['pgrp'] not in absence['groups'],'recorded absence membership');pids.add(row['pid'])
need(len(pids)==178,'complete saved process row set');false(absence)
for path,h in list(CHECKED.items()):raw(path,h)
need(not OUT.exists(),'fresh independent evidence directory')
OUT.mkdir()
record={'schema':'failed_main_prefix1713_actual_preparation_independent_controls_v2',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'metadata_and_terminal_consistent_full_copy_audit_pending',
    'checked_files':CHECKED,'control_hashes':{n:CHECKED[str(BUILD/n)] for n in CONTROL_NAMES},
    'module_count':1713,'lineages':kinds,'snapshot_index_descriptors':18973,'resource_samples_checked':count,
    'peak_sampled_rss_bytes':peak,'minimum_headroom_bytes':minimum,'elapsed_seconds':receipt['elapsed_seconds'],
    'saved_group_count':80,'raw_absence_rows_checked':178,'actual_control_files_read':8,
    'actual_objects_or_snapshot_bytes_or_toolchain_or_archive_read_by_reviewer':False,
    'eight_controls_are_not_full_copy_verification':True,'root_bounded_verify_prepared_report_pending':True,
    'actual_proof_tools_executed':False,'kernel_certificate':False,'execute_authorized':False,
    'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False}
with (OUT/'controls-review.json').open('x') as stream:json.dump(record,stream,indent=2,sort_keys=True);stream.write('\n')
print(json.dumps({k:v for k,v in record.items() if k not in ('checked_files','control_hashes')},sort_keys=True))
