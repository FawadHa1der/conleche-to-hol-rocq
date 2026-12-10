"""Fictional source-only checks. No payload/archive/proc/runtime observations."""
from pathlib import Path
import ast
import copy
import datetime
import hashlib
import json
import shlex

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / 'persistent-string-promotion-recovery-gate-source-v9/recovery_operational_v9.py'
POST = HERE.parent / 'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py'
OUTER = HERE.parent / 'launch-persistent-string-promotion-actual-v9.py'
ALLOWED = {HERE/'recovery_operational_v10.py', OLD, POST, OUTER}
original_read = Path.read_bytes


def source_bytes(path):
    if path not in ALLOWED:
        raise AssertionError('fictional test attempted a non-source read: '+str(path))
    return original_read(path)


source = source_bytes(HERE/'recovery_operational_v10.py')
old = source_bytes(OLD)
post = source_bytes(POST)
outer = source_bytes(OUTER)
namespace = {'__name__':'fictional_history_v10'}
exec(compile(source, '<V10 source-only module>', 'exec'), namespace)
checks = []


def check(name, value):
    if not value:
        raise AssertionError(name)
    checks.append(name)


def rejects(name, action):
    try:
        action()
    except (ValueError, KeyError, TypeError):
        checks.append(name)
    else:
        raise AssertionError('accepted bad fictional case: '+name)


old_tree, new_tree = ast.parse(old), ast.parse(source)
old_funcs = {node.name:node for node in old_tree.body if isinstance(node,(ast.FunctionDef,ast.ClassDef))}
new_funcs = {node.name:node for node in new_tree.body if isinstance(node,(ast.FunctionDef,ast.ClassDef))}
for name in old_funcs:
    if name != 'later_history':
        check('old_definition_unchanged:'+name, ast.dump(old_funcs[name],include_attributes=False)==ast.dump(new_funcs[name],include_attributes=False))
old_assignments = [ast.dump(node,include_attributes=False) for node in old_tree.body if isinstance(node,(ast.Assign,ast.AnnAssign))]
new_assignments = [ast.dump(node,include_attributes=False) for node in new_tree.body if isinstance(node,(ast.Assign,ast.AnnAssign))]
check('all_old_constants_retained_identically', all(value in new_assignments for value in old_assignments))
check('source_baseline_pin', hashlib.sha256(old).hexdigest()=='bf174f0efc624744185db32f75a1abc375f6d8d6386eec45a5123e1ed75a4204')
check('post_validator_pin', hashlib.sha256(post).hexdigest()=='35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3')

argv = ['/fictional/python','-I','-B','-c','fictional exact loader','/fictional/outer.py','a'*64,'/fictional/root.json','b'*64]


def outcome(code=0, start=1, finish=2):
    return {'schema':namespace['V10_FULL_OUTCOME_SCHEMA'],'started_utc':stamp(start),'finished_utc':stamp(finish),
            'outer_exit_code':code,'launcher_pid':710,'proof_acceptance':False,'full_port_complete':False}


def stamp(second):
    return '2026-01-01T00:00:'+str(second).zfill(2)+'+00:00'


def full_collection(value, session=None, split=False):
    output = json.dumps(value,sort_keys=True)+'\n'
    def result(text, code=None, sid=None):
        value={'chunk_id':'fictional','wall_time_seconds':0.1,'original_token_count':1,'output':text}
        if code is not None:value['exit_code']=code
        if sid is not None:value['session_id']=sid
        return value
    start={'tool':'exec_command','arguments':{'cmd':shlex.join(argv),'workdir':namespace['ROOT'],'yield_time_ms':1000,'max_output_tokens':1000},'tool_result':None}
    polls=[]
    if session is None:
        start['tool_result']=result(output,value['outer_exit_code'])
    else:
        boundary=len(output)//2 if split else 0
        start['tool_result']=result(output[:boundary],sid=session)
        polls=[{'tool':'write_stdin','arguments':{'session_id':session,'chars':'','yield_time_ms':1000,'max_output_tokens':1000},
                'tool_result':result(output[boundary:],value['outer_exit_code']),'recorded_utc':stamp(3)}]
    last=polls[-1] if polls else start
    return {'schema':namespace['V10_FULL_COLLECTION_SCHEMA'],'recorded_utc':stamp(4),'session_id':session,
            'tool':last['tool'],'arguments':copy.deepcopy(last['arguments']),'tool_result':copy.deepcopy(last['tool_result']),
            'start':start,'collections':polls,'direct_tool_terminal_collected':True,'proof_acceptance':False,'full_port_complete':False}


for code in (0,1):
    validate=namespace['v10_collection_validator'](post,namespace['V10_FULL_COLLECTION_SCHEMA'],code)
    for sid in (None,55):
        value=outcome(code); collection=full_collection(value,sid,True); before=copy.deepcopy(collection)
        validate(collection,argv,value)
        check('full11_valid_'+str((code,sid)),collection==before)

value=outcome(1); good=full_collection(value)
validate=namespace['v10_collection_validator'](post,namespace['V10_FULL_COLLECTION_SCHEMA'],1)
mutations={
 'wrong_schema':lambda c:c.update(schema='wrong'),
 'invented_sync_session':lambda c:c.update(session_id=55),
 'false_terminal':lambda c:c.update(direct_tool_terminal_collected=False),
 'top_exit_zero':lambda c:c['tool_result'].update(exit_code=0),
 'raw_exit_zero':lambda c:c['start']['tool_result'].update(exit_code=0),
 'wrong_dispatch':lambda c:c['start']['arguments'].update(cmd='fictional wrong command'),
 'tty_true':lambda c:c['start']['arguments'].update(tty=True),
 'wrong_workdir':lambda c:c['start']['arguments'].update(workdir='/fictional'),
 'missing_raw_chunk':lambda c:c['start']['tool_result'].pop('chunk_id'),
 'negative_elapsed':lambda c:c['start']['tool_result'].update(wall_time_seconds=-1),
 'nonfinite_elapsed':lambda c:c['start']['tool_result'].update(wall_time_seconds=float('inf')),
 'acceptance_true':lambda c:c.update(proof_acceptance=True),
 'extra_collection_field':lambda c:c.update(extra=True),
 'extra_raw_field':lambda c:c['start']['tool_result'].update(extra=True),
}
for name,mutate in mutations.items():
    bad=copy.deepcopy(good);mutate(bad);rejects(name,lambda bad=bad:validate(bad,argv,value))
for name,text in [('compact',json.dumps(value,sort_keys=True,separators=(',',':'))+'\n'),('extra_newline',json.dumps(value,sort_keys=True)+'\n\n')]:
    bad=copy.deepcopy(good);bad['tool_result']['output']=text;bad['start']['tool_result']['output']=text
    rejects('exact_stdout_'+name,lambda bad=bad:validate(bad,argv,value))
bad=full_collection(value,55,True);bad['collections'][0]['arguments']['session_id']=56
rejects('wrong_poll_session',lambda:validate(bad,argv,value))
bad=full_collection(value,55,True);bad['start']['tool_result']['exit_code']=1
rejects('early_terminal',lambda:validate(bad,argv,value))
bad=full_collection(value,55,True);bad['collections'][0]['tool_result']['session_id']=55
rejects('terminal_session_retained',lambda:validate(bad,argv,value))
rejects('boolean_expected_exit',lambda:namespace['v10_collection_validator'](post,namespace['V10_FULL_COLLECTION_SCHEMA'],True))
rejects('wrong_pure_source',lambda:namespace['v10_collection_validator'](post+b' ',namespace['V10_FULL_COLLECTION_SCHEMA'],1))

# Fixture collaborator for pinned input reads. No real root review, archive,
# payload, process or toolchain is opened. These tests isolate history linkage;
# template-source binding is reviewed separately from this fake collaborator.
class FictionalInputs:
    def __init__(self):self.docs={};self.raws={};self.pins={}
    def add(self,path,value):
        raw=(json.dumps(value,sort_keys=True)+'\n').encode();sha=hashlib.sha256(raw).hexdigest()
        self.docs[path]=copy.deepcopy(value);self.raws[path]=raw;self.pins[path]=sha
        return {'path':path,'sha256':sha}
    def add_raw(self,path,raw):
        sha=hashlib.sha256(raw).hexdigest();self.raws[path]=raw;self.pins[path]=sha
        return {'path':path,'sha256':sha}
    def doc(self,value):
        namespace['ref'](value)
        if self.pins.get(value['path'])!=value['sha256']:raise ValueError('fixture descriptor mismatch')
        return copy.deepcopy(self.docs[value['path']])
    def raw(self,value):
        if value==namespace['fixed']('post'):return post
        namespace['ref'](value)
        if self.pins.get(value['path'])!=value['sha256']:raise ValueError('fixture raw descriptor mismatch')
        return self.raws[value['path']]
    def json(self,path,sha):return self.doc({'path':path,'sha256':sha})


def add_job(inputs,label,sid,code,start,finish,leader):
    value=outcome(code,start,finish);value['launcher_pid']=710+leader
    collection=full_collection(value,sid,True)
    collection['recorded_utc']=stamp(finish+2)
    if collection['collections']:collection['collections'][0]['recorded_utc']=stamp(finish+1)
    receipt={'schema':1,'exit_code':code,'runner_sha256':'fictional-runner','scope':'command execution evidence only',
             'status':'command_passed_not_proof_accepted' if code==0 else 'command_failed',
             'started_utc':stamp(start),'finished_utc':stamp(finish),'proof_acceptance':False,'full_port_complete':False,
             'leader':{'pid':900+leader,'pgrp':900+leader,'ppid':710+leader,'rss_bytes':1,'start_ticks':1,'state':'R'}}
    start_record={'launcher_pid':710+leader,'recorded_utc':stamp(start),'proof_acceptance':False,'full_port_complete':False}
    return {'session_id':sid,'role':'whole_failed_generation_preservation',
            'collection':inputs.add('/fictional/'+label+'/collection.json',collection),
            'outcome':inputs.add('/fictional/'+label+'/outcome.json',value),
            'launch_start':inputs.add('/fictional/'+label+'/start.json',start_record),
            'collection_schema':namespace['V10_FULL_COLLECTION_SCHEMA'],'outcome_schema':namespace['V10_FULL_OUTCOME_SCHEMA'],
            'exit_code':code,'receipt_refs':[inputs.add('/fictional/'+label+'/receipt.json',receipt)],
            'actual_command_count':1,'all_command_receipts_listed':True,'control_pids':[710+leader],'preservation':None}


# Preserve actual legacy positive-session predicate implementations in fixtures.
legacy_names={'require','integer','timestamp','prefix_timestamp','false_flags','validate_leader','leader_union','collected_pair'}
legacy_nodes=[node for node in ast.parse(outer).body if isinstance(node,ast.FunctionDef) and node.name in legacy_names]
legacy={'datetime':datetime,'re':__import__('re'),'same_json':namespace['same'],'strict_json_loads':json.loads,'RUNNER_SHA':'fictional-runner'}
exec(compile(ast.Module(body=legacy_nodes,type_ignores=[]),'<retained legacy source predicates>','exec'),legacy)


def history_case(failed_sid=None,preserver_sid=88):
    inputs=FictionalInputs()
    failed=add_job(inputs,'failed',failed_sid,1,1,2,1)
    success=add_job(inputs,'success',preserver_sid,0,5,6,2)
    manifest=inputs.add('/fictional/manifest.json',{'fictional':True})
    refs=[failed['collection'],manifest,success['collection']]
    review={'schema':'persistent_string_promotion_later_failure_preservation_review_v7','reviewer':'fictional-independent','recorded_utc':stamp(10),
            'failed_collection':failed['collection'],'whole_generation_manifest':manifest,'preservation_collections':[success['collection']],
            'checked_files':{value['path']:value['sha256'] for value in refs},'whole_generation_preserved':True,'originals_unchanged':True,
            'usable_as_origin':False,'blocking_findings':[],'proof_acceptance':False,'full_port_complete':False}
    review_ref=inputs.add('/fictional/review.json',review)
    record={'schema':'persistent_string_promotion_later_failure_preservation_v7','issuer':'root','recorded_utc':stamp(11),
            'failed_session':failed_sid,'failed_collection':failed['collection'],'whole_generation_manifest':manifest,
            'whole_generation_preserved':True,'originals_unchanged':True,'usable_as_origin':False,'preserved_by_sessions':[preserver_sid],
            'independent_review':review_ref,'proof_acceptance':False,'full_port_complete':False}
    failed['preservation']=inputs.add('/fictional/preservation.json',record)
    history={'schema':'persistent_string_promotion_post_disposition_history_v7','issuer':'root','recorded_utc':stamp(12),
             'root_disposition':{'path':'/fictional/root.json','sha256':'c'*64},'all_jobs_since_disposition_listed':True,
             'all_command_receipts_listed':True,'jobs':[failed,success],'all_known_control_pids':[711,712],
             'proof_acceptance':False,'full_port_complete':False}
    context={'leaders':[],'pids':[],'sessions':set(),'receipt_paths':[],'after':namespace['utc'](stamp(0)),
             'disposition':history['root_disposition']}
    return inputs,history,context


actual_template_helper=namespace['v10_template_argv']
actual_receipt_helper=namespace['v10_preservation_receipt']
def fixture_argv(inputs,spec,legacy,history):
    if spec != namespace['V10_TEMPLATE_SPECS'][0]:raise ValueError('fictional unmatched second template')
    return argv
namespace['v10_template_argv']=fixture_argv
namespace['v10_preservation_receipt']=lambda *unused:None
try:
    for failed_sid,preserver_sid in [(None,88),(77,None),(None,None),(77,88)]:
        inputs,history,context=history_case(failed_sid,preserver_sid)
        href=inputs.add('/fictional/history.json',history)
        result=namespace['later_history'](inputs,href,context,legacy,json.loads)
        expected=sorted(sid for sid in (failed_sid,preserver_sid) if sid is not None)
        check('history_null_linkage_'+str((failed_sid,preserver_sid)),len(result[0])==2 and result[1]==[711,712] and result[3]==expected)
    for name,mutate in {
        'omitted_receipt':lambda h:h['jobs'][0].update(receipt_refs=[]),
        'omitted_control':lambda h:h['jobs'][0].update(control_pids=[999]),
        'duplicate_collection':lambda h:h['jobs'][1].update(collection=h['jobs'][0]['collection']),
        'invented_failed_session':lambda h:h['jobs'][0].update(session_id=77),
        'omitted_preserver':lambda h:h['jobs'].pop(),
        'wrong_complete_union':lambda h:h.update(all_known_control_pids=[711]),
    }.items():
        inputs,history,context=history_case(None,88);mutate(history);href=inputs.add('/fictional/history.json',history)
        rejects(name,lambda:namespace['later_history'](inputs,href,context,legacy,json.loads))
finally:
    namespace['v10_template_argv']=actual_template_helper
    namespace['v10_preservation_receipt']=actual_receipt_helper


def receipt_case():
    inputs=FictionalInputs();e=namespace['E'];root=namespace['ROOT'];python=namespace['PYTHON']
    outer=e+'/persistent-string-promotion-generation4-preservation-actual-v1'
    source=e+'/persistent-string-promotion-generation4-preservation-source-v1'
    policy={'lock':'/workspace/.proof-linux/proof.lock','reserve_bytes':7*2**30,'rss_cap_bytes':2*2**30,'sampling_seconds':0.1,'timeout_seconds':600}
    loader=inputs.add_raw('/fictional/worker-loader.txt',b'fictional loader; never executed')
    worker=inputs.add('/fictional/worker.py',{'fictional':True})
    worker_argv=[python,'-I','-B','-c',inputs.raw(loader).decode(),worker['path'],worker['sha256']]
    evidence='/workspace/.proof-native/persistent-string-promotion-generation4-preservation-jobs-v1'
    outputs=[e+'/persistent-string-promotion-failure-v4/'+name for name in ('inventory-before.json','inventory-after.json','whole-failed-generation.tar.gz','archive-manifest.json')]
    original_input=inputs.add('/fictional/input.json',{'fixture':True})
    recipe={'schema':'persistent_string_promotion_generation4_preservation_source_recipe_v1','execution_authorization':False,
            'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False,'cwd':root,
            'python':{'path':python,'sha256':namespace['PYTHON_SHA']},'worker':worker,'loader':loader,'worker_command_argv':worker_argv,
            'runner':{'path':'/fictional/runner.py','sha256':'fictional-runner'},'policy':policy,'job_evidence_root':evidence,
            'expected_output_paths':outputs,'exact_input_sha256':{original_input['path']:original_input['sha256']}}
    recipe_ref=inputs.add(source+'/launch-recipe.json',recipe)
    root_ref=inputs.add('/fictional/root.json',{'worker':worker,'checked_files':{recipe_ref['path']:recipe_ref['sha256']}})
    args=[python,'-I','-B','-c','fictional root loader','/fictional/launcher.py','a'*64,root_ref['path'],root_ref['sha256']]
    inputs.pins[args[5]]=args[6];inputs.raws[args[5]]=b'fictional source already bound by outer fixture'
    start_ref=inputs.add(outer+'/launch-start.json',{'root_review_sha256':args[8]})
    scan_ref=inputs.add(outer+'/group-absence.json',{'fictional':True})
    preflight={'schema':'promotion_generation4_preservation_preflight_v1','root_serial_slot_assigned':True,'command_argv':worker_argv,
               'policy':policy,'checked_inputs':{recipe_ref['path']:recipe_ref['sha256']},'proof_acceptance':False,'full_port_complete':False}
    preflight_ref=inputs.add(outer+'/preflight.json',preflight)
    pins={**preflight['checked_inputs'],**recipe['exact_input_sha256'],root_ref['path']:root_ref['sha256'],args[5]:args[6],
          start_ref['path']:start_ref['sha256'],scan_ref['path']:scan_ref['sha256'],preflight_ref['path']:preflight_ref['sha256']}
    receipt_policy={k:v for k,v in policy.items() if k!='lock'}
    receipt_policy.update(admission='headroom >= RSS cap + reserve',live='headroom >= reserve; summed process-group RSS <= cap',warning='sampling is not an allocation reservation or hard cgroup limit')
    receipt={'command':worker_argv,'cwd':root,'runner_sha256':'fictional-runner','executable':recipe['python'],
             'status':'command_passed_not_proof_accepted','policy':receipt_policy,'expected_outputs':outputs,'inputs':pins}
    before=inputs.add(outputs[0],{'fictional':'before'})
    after=inputs.add(outputs[1],{'fictional':'after'})
    archive=inputs.add_raw(outputs[2],b'fictional archive; never an actual archive')
    manifest=inputs.add(outputs[3],{'inventory_before_sha256':before['sha256'],'inventory_after_sha256':after['sha256']})
    inputs.provenance={'manifest':manifest,'archive':archive}
    receipt['outputs']={ref['path']:ref['sha256'] for ref in [before,after,archive,manifest]}
    attempt=evidence+'/20260101T000001-'+'a'*32
    receipt_ref=inputs.add(attempt+'/receipt.json',receipt)
    job={'exit_code':0,'actual_command_count':1,'receipt_refs':[receipt_ref],'launch_start':start_ref}
    value={'attempt':attempt,'receipt_sha256':receipt_ref['sha256'],'command_argv':worker_argv,'runner_status':receipt['status'],
           'status':'command_passed_not_proof_accepted','usable_as_origin':False}
    return inputs,job,value,args,receipt


legacy['v10_provenance']=lambda inputs,history:inputs.provenance
inputs,job,value,args,receipt=receipt_case()
namespace['v10_preservation_receipt'](inputs,job,value,args,legacy,{})
check('full_receipt_exact_source_recipe_link',True)
for name,mutate in {
    'wrong_worker_command':lambda r:r.update(command=['fictional wrong worker']),
    'wrong_runner':lambda r:r.update(runner_sha256='wrong'),
    'wrong_executable':lambda r:r.update(executable={'path':'/fictional/wrong','sha256':'e'*64}),
    'wrong_policy':lambda r:r['policy'].update(rss_cap_bytes=1),
    'missing_output':lambda r:r['expected_outputs'].pop(),
    'omitted_input':lambda r:r['inputs'].pop('/fictional/input.json'),
    'missing_successful_output_digest':lambda r:r['outputs'].pop(next(iter(r['outputs']))),
    'wrong_successful_output_digest':lambda r:r['outputs'].update({next(iter(r['outputs'])):'e'*64}),
}.items():
    inputs,job,value,args,receipt=receipt_case();mutate(receipt)
    updated=inputs.add(value['attempt']+'/receipt.json',receipt);job['receipt_refs']=[updated];value['receipt_sha256']=updated['sha256']
    rejects(name,lambda:namespace['v10_preservation_receipt'](inputs,job,value,args,legacy,{}))
inputs,job,value,args,receipt=receipt_case();job['receipt_refs'][0]['path']='/fictional/unrelated/receipt.json'
rejects('unrelated_receipt_substitution',lambda:namespace['v10_preservation_receipt'](inputs,job,value,args,legacy,{}))
inputs,job,value,args,receipt=receipt_case();value['attempt']='/fictional/wrong-attempt'
rejects('wrong_evidence_root',lambda:namespace['v10_preservation_receipt'](inputs,job,value,args,legacy,{}))
inputs,job,value,args,receipt=receipt_case();job['exit_code']=1;value['status']='preservation_failed'
rejects('outer_failure_with_passed_runner',lambda:namespace['v10_preservation_receipt'](inputs,job,value,args,legacy,{}))
inputs,job,value,args,receipt=receipt_case();job['exit_code']=1;value['status']='preservation_failed';value['runner_status']='command_failed';receipt['status']='command_failed';receipt['outputs']={}
updated=inputs.add(value['attempt']+'/receipt.json',receipt);job['receipt_refs']=[updated];value['receipt_sha256']=updated['sha256']
namespace['v10_preservation_receipt'](inputs,job,value,args,legacy,{})
check('failed_receipt_keeps_empty_outputs',True)

inputs=FictionalInputs();before=inputs.add(namespace['E']+'/pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v',{'fixture':True})
old_hash='5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f'
before['sha256']=old_hash;inputs.pins[before['path']]=old_hash
provenance_calls=[]
def provenance(i,h):
    provenance_calls.append((i,h));return {'before_source':before}
mapping={namespace['ROOT']+'/rocq/AguaLArenaPoolCopy0Loop.v':old_hash}
namespace['v10_historical_checked_map'](inputs,mapping,{'v10_provenance':provenance},{'fictional':True})
check('sole_historical_read_requires_provenance',len(provenance_calls)==1)
rejects('no_provenance_no_historical_read',lambda:namespace['v10_historical_checked_map'](inputs,mapping,{},{}))
rejects('other_old_hash_never_redirects',lambda:namespace['v10_historical_checked_map'](inputs,{next(iter(mapping)):'f'*64},{'v10_provenance':provenance},{}))
rejects('other_path_never_redirects',lambda:namespace['v10_historical_checked_map'](inputs,{'/fictional/other.v':old_hash},{'v10_provenance':provenance},{}))
rejects('wrong_provenance_path_never_redirects',lambda:namespace['v10_historical_checked_map'](inputs,mapping,{'v10_provenance':lambda i,h:{'before_source':{'path':'/fictional/wrong-before.v','sha256':old_hash}}},{}))

print(json.dumps({'schema':'persistent_string_promotion_v10_history_source_checks_v1','check_count':len(checks),'checks':checks,
                  'all_passed':True,'helper_sha256':hashlib.sha256(source).hexdigest(),
                  'fixture_template_provider_used_only_for_history_linkage_tests':True,
                  'actual_payload_archive_process_or_job_reads':False,'actual_jobs_launched':False,
                  'proof_acceptance':False,'full_port_complete':False},indent=2,sort_keys=True))
