"""Independent fictional writer lifecycle; never validates actual proof inputs.

The writer main and conserved physical reader definitions run unchanged. Only
fixed path/source constants and sys.argv are rebound to an exclusive temporary
tree. The materializer source is an explicitly fictional routing substitute:
its successful return is NOT production preparation/materialization acceptance.
Fault wrappers call conserved readers/writers except at declared failure points.
"""
import ast
import contextlib
import copy
import hashlib
import io
import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace

R=Path('/workspace/conleche-to-hol-rocq')
E=R/'verification/cloud/evidence'
H=E/'persistent-string-promotion-gate-materialization-source-v1'
BASE=E/'persistent-string-promotion-boundary-preparation-source-v2/prepare.py'
BASE_SHA='abe2a23f09e92eaec8ee745ecf2c07c2040fde81b517ea5c5b389df86595149e'
def sha(raw):return hashlib.sha256(raw).hexdigest()
def encoded(value):return (json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def reference(p,raw):return {'path':str(p),'sha256':sha(raw)}
def write(p,raw):
    with p.open('xb')as f:f.write(raw)
    return reference(p,raw)
def put(p,value):return write(p,encoded(value))

base=BASE.read_bytes();assert sha(base)==BASE_SHA
build=(H/'build_source.py').read_bytes();bt=ast.parse(build)
header=ast.literal_eval(next(n.value for n in bt.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='header'for t in n.targets)))
names=ast.literal_eval(next(n.value.func.value for n in bt.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='HELPERS'for t in n.targets))).split()
definitions=[n for n in ast.parse(base).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name in names]
assert len(definitions)==21
additions=(H/'writer_additions.py').read_bytes()
assembled=(H/'materialize.py').read_bytes()
assert sha(assembled)=='8bc23aad9e98ace228a766693bf2c76033358b9d951a83db7becfc019e02ceb4'
source_tree=ast.parse(additions)
original_main=next(n for n in source_tree.body if isinstance(n,ast.FunctionDef)and n.name=='main')
checks=[]

SUBSTITUTE='''"""FICTIONAL ROUTING SUBSTITUTE. NO PRODUCTION OR ACTUAL ACCEPTANCE."""
import json, hashlib
OUTPUT={dest!r};HISTORY_PATH={history!r};GATE_PATH={gate!r}
ORIGINAL_PATH={original!r};BINDING_PATH={binding!r}
EVENTS=[];FAULT=None
def enc(value):return (json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\\n').encode()
def ref(path,raw):return {{'path':path,'sha256':hashlib.sha256(raw).hexdigest()}}
def prepare(binding,buffers):
    EVENTS.append('fictional_prepare')
    prior=json.loads(buffers[BINDING_PATH]);assert set(binding)==set(prior)
    assert {{k:v for k,v in binding.items()if k!='input_refs'}}=={{k:v for k,v in prior.items()if k!='input_refs'}}
    assert set(binding['input_refs'])==set(buffers)
    if FAULT=='prepare_refuses':raise ValueError('injected fictional prepare refusal')
    if FAULT=='prepare_short':return (None,)
    result=json.loads(buffers[ORIGINAL_PATH]);result['complete_input_refs']=binding['input_refs']
    if FAULT=='prepare_changes_leaders':result['leaders'].reverse()
    return (result,None,None,None,None,None,None)
def materialize(binding,buffers,issuance):
    EVENTS.append('fictional_materialize')
    if FAULT=='materialize_refuses':raise ValueError('injected fictional materialize refusal')
    prepared=prepare(binding,buffers)[0]
    assert len(issuance)==9 and issuance['issuer']=='root'
    gate={{'input_refs':binding['input_refs'],'issued_utc':issuance['issued_utc'],'proof_acceptance':False,'full_port_complete':False,**{{'fictional_'+str(i):i for i in range(22)}}}}
    if FAULT=='materialize_wrong_map':gate['input_refs']={{}}
    if FAULT=='materialize_wrong_utc':gate['issued_utc']='2025-01-01T00:00:00+00:00'
    raw=enc(gate);gr=ref(GATE_PATH,raw)
    result={{'history':prepared['history'],'history_ref':prepared['history_ref'],'gate':gate,'gate_ref':gr,'guard_arguments':[GATE_PATH,gr['sha256']]}}
    if FAULT=='materialize_wrong_args':result['guard_arguments'].reverse()
    if FAULT=='materialize_wrong_ref':result['gate_ref']['sha256']='0'*64
    if FAULT=='materialize_changes_history':result['history']={{'fictional_changed':True}}
    return result
'''

def namespace():
    ns={'__name__':'_fictional_writer_lifecycle'}
    exec(compile(assembled,str(H/'materialize.py'),'exec'),ns)
    assert ns['main'].__code__.co_name=='main'
    return ns

def run_case(name,fault=None,mutation=None):
  with tempfile.TemporaryDirectory(prefix='fictional-gate-writer-')as directory:
    root=Path(directory);control=root/'controls';inputs=root/'inputs';dest=root/'bindings';attempt=root/'attempt'
    for p in (control,inputs,dest):p.mkdir()
    ns=namespace();events=[]
    paths={'ROOT':root,'SELF':inputs/'writer.py','MATERIALIZER':inputs/'fictional_materializer.py','MATERIALIZER_REVIEW':control/'materializer-review.json','ROOT_REVIEW':control/'writer-review.json','REQUEST':control/'request.json','CAPSULE':control/'capsule.json','REPORT':control/'report.json','PREPARATION_ACCEPTANCE':control/'preparation-acceptance.json','BOUNDARY_ACCEPTANCE':control/'boundary-acceptance.json','BOUNDARY_COLLECTION':inputs/'boundary-collection.json','DEST':dest,'HISTORY':dest/'post-disposition-history.json','GATE':dest/'root-one-shot-gate.json','ATTEMPT':attempt}
    ns.update(paths)
    original_path=dest/'preparation-result.json';binding_path=inputs/'binding.json'
    source_ref=write(paths['SELF'],b'# FICTIONAL WRITER BYTE-IDENTITY SENTINEL ONLY\n')
    substitute=SUBSTITUTE.format(dest=str(dest),history=str(paths['HISTORY']),gate=str(paths['GATE']),original=str(original_path),binding=str(binding_path)).encode()
    materializer_ref=write(paths['MATERIALIZER'],substitute);ns['MATERIALIZER_SHA']=materializer_ref['sha256']
    when='2025-01-01T00:00:00+00:00'
    review={'issuer':'root','recorded_utc':when,'source_review_passed':True,'blocking_findings':[],'checked_files':{materializer_ref['path']:materializer_ref['sha256']},'proof_acceptance':False,'full_port_complete':False,'fictional':True}
    materializer_review_ref=put(paths['MATERIALIZER_REVIEW'],review);ns['MATERIALIZER_REVIEW_SHA']=materializer_review_ref['sha256']
    review=copy.deepcopy(review);review['checked_files'].update({source_ref['path']:source_ref['sha256'],materializer_review_ref['path']:materializer_review_ref['sha256']})
    writer_review_ref=put(paths['ROOT_REVIEW'],review)
    payload=b'FICTIONAL PAYLOAD\n';payload_ref=write(inputs/'payload.txt',payload)
    binding={'schema':'FICTIONAL binding for orchestration only','issuer':'root','recorded_utc':when,'input_refs':{payload_ref['path']:payload_ref['sha256']},'proof_acceptance':False,'full_port_complete':False}
    binding_ref=put(binding_path,binding)
    history={'fictional':True,'leaders':[3001,2000],'sessions':[900,600]};history_ref=put(paths['HISTORY'],history);history_initial=paths['HISTORY'].stat()
    original={k:False for k in ns['PREPARATION_FIELDS'].split()}
    original.update(schema='persistent_string_promotion_v8_boundary_preparation_v1',history=history,history_ref=history_ref,complete_input_refs={payload_ref['path']:payload_ref['sha256'],history_ref['path']:history_ref['sha256']},leaders=[3001,2000],required_absent_pids=[700,500],latest_history_utc=when,post_disposition_sessions=[900,600],archive_representation={'fictional':True})
    original_ref=put(original_path,original)
    anchors={key:put(inputs/(key+'.json'),{'fictional':True,'name':key})for key in ('source','root_source_review','preparation_collection','preparation_outcome','scan_activation','scan_collection','scan_outcome','scan_raw','final_absence')}
    anchors.update(original_binding=binding_ref,original_preparation=original_ref)
    capsule={k:None for k in ns['CAPSULE_FIELDS'].split()}
    capsule.update(schema='persistent_string_promotion_final_boundary_review_capsule_v1',issuer='root',recorded_utc=when,all_relevant_controls_listed=True,no_intervening_command_jobs=True,actual_review_authorized=True,proof_acceptance=False,full_port_complete=False,**anchors)
    pins={v['path']:v['sha256']for v in [source_ref,materializer_ref,materializer_review_ref,writer_review_ref,payload_ref,history_ref,*anchors.values()]}
    capsule['input_refs']=pins
    capsule_ref=put(paths['CAPSULE'],capsule)
    report={k:None for k in ns['BOUNDARY_FIELDS'].split()}
    report.update(schema='FICTIONAL report for routing only',reviewer='FICTIONAL peer',recorded_utc=when,checked_files={**pins,capsule_ref['path']:capsule_ref['sha256']},final_root_absence=anchors['final_absence'],actual_boundary_review_passed=True,blocking_findings=[],compiler_launch_authorized=False,proof_acceptance=False,full_port_complete=False)
    report_ref=put(paths['REPORT'],report)
    prep={k:False for k in ns['PREPARATION_ACCEPTANCE_FIELDS'].split()}
    prep.update(schema='persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2',issuer='root',recorded_utc=when,checked_files={v['path']:v['sha256']for v in (original_ref,history_ref,anchors['preparation_collection'])},preparation_result=original_ref,history=history_ref,tool_terminal_collection=anchors['preparation_collection'],actual_tool_session=123456,actual_tool_terminal_collected=True,actual_tool_terminal_exit_code=0,actual_full_preparation_accepted=True,exact_reviewed_dispatch_and_full_collection_verified=True,both_complete_input_pass_journals_verified=True,input_count=1,input_bytes_per_pass=len(payload),complete_input_count_with_history=2)
    terminal_ref=put(paths['BOUNDARY_COLLECTION'],{'fictional':True,'never_an_actual_tool_collection':True})
    boundary={k:None for k in ns['BOUNDARY_ACCEPTANCE_FIELDS'].split()}
    boundary.update(schema='persistent_string_promotion_final_boundary_root_terminal_acceptance_v1',issuer='root',recorded_utc=when,capsule=capsule_ref,independent_boundary_review=report_ref,tool_terminal_collection=terminal_ref,actual_tool_terminal_reviewed=True,actual_boundary_terminal_accepted=True,proof_acceptance=False,full_port_complete=False)
    if mutation:mutation(prep,boundary)
    prep_ref=put(paths['PREPARATION_ACCEPTANCE'],prep);boundary_ref=put(paths['BOUNDARY_ACCEPTANCE'],boundary)
    request={k:None for k in ns['REQUEST_FIELDS'].split()}
    request.update(schema='persistent_string_promotion_gate_materialization_root_request_v1',issuer='root',issued_utc='2025-01-02T00:00:00+00:00',source=source_ref,root_source_review=writer_review_ref,capsule=capsule_ref,independent_boundary_review=report_ref,preparation_root_acceptance=prep_ref,boundary_root_acceptance=boundary_ref,one_shot=True,serial_slot_assigned=True,no_intervening_command_jobs=True,late_gate_utc_after_capture_authorized=True,proof_acceptance=False,full_port_complete=False)
    request_ref=put(paths['REQUEST'],request)
    ns['sys']=SimpleNamespace(argv=[str(paths['SELF']),source_ref['sha256'],request_ref['sha256']])
    final_pins={**pins,capsule_ref['path']:capsule_ref['sha256'],report_ref['path']:report_ref['sha256']}
    first=[];second=[];identity_count={};held={};injected=[];capture_phase=[False]
    exact_read=ns['read_leaf'];exact_write=ns['write_bytes'];exact_check=ns['check_identity'];exact_load=ns['load_materializer']
    def reading(p,d,retain,snapshot=None):
        if snapshot is not None and capture_phase[0]:
            (first if retain else second).append(str(p));events.append(('first:'if retain else'second:')+str(p))
            if fault=='second_hash_failure'and not retain and not injected and p==inputs/'payload.txt':
                injected.append(fault);p.write_bytes(p.read_bytes()+b'fictional changed')
        return exact_read(p,d,retain,snapshot)
    def checking(p,snapshot):
        events.append('identity:'+str(p));identity_count[str(p)]=identity_count.get(str(p),0)+1
        return exact_check(p,snapshot)
    def writing(p,raw):
        events.append('write:'+p.name)
        assert p!=paths['HISTORY'],'writer attempted to rewrite accepted history'
        if p==attempt/'declared-input-refs.json':capture_phase[0]=True
        if p==attempt/'issuance.json':
            assert set(first)==set(second)==set(final_pins)
            assert len(first)==len(second)==len(final_pins)
            assert 'fictional_prepare'in events and 'fictional_materialize'not in events
        if p==attempt/'materialization-result.json'and fault=='history_inode_replaced':
            replacement=dest/'replacement';replacement.write_bytes(paths['HISTORY'].read_bytes());replacement.replace(paths['HISTORY']);injected.append(fault)
        if p==attempt/'materialization-result.json'and fault=='gate_race':
            paths['GATE'].write_bytes(b'FICTIONAL COMPETING GATE');injected.append(fault)
        if p==paths['GATE']:
            assert events.count('fictional_prepare')==2 and events.count('fictional_materialize')==1
            if fault=='partial_gate_write':
                with p.open('xb')as f:f.write(raw[:11])
                injected.append(fault);raise OSError('injected gate write/fsync failure after bytes')
        if p==attempt/'metadata-capture.json'and fault=='post_gate_persistence':
            injected.append(fault);raise OSError('injected post-gate metadata persistence refusal')
        return exact_write(p,raw)
    def loading(raw):
        module=exact_load(raw);module['EVENTS']=events;module['FAULT']=fault;held['module']=module;events.append('exact_load_of_fictional_source');return module
    ns.update(read_leaf=reading,check_identity=checking,write_bytes=writing,load_materializer=loading)
    if fault=='source_hash':ns['sys'].argv[1]='0'*64
    if fault=='request_hash':ns['sys'].argv[2]='0'*64
    if fault=='occupied_attempt':attempt.mkdir();(attempt/'occupied-sentinel').write_bytes(b'preserve')
    if fault=='occupied_gate':paths['GATE'].write_bytes(b'FICTIONAL OCCUPIED GATE')
    stream=io.StringIO()
    with contextlib.redirect_stdout(stream):code=ns['main']()
    stdout=stream.getvalue().encode();outcome=json.loads(stdout)
    assert code in(0,1)and outcome['schema']=='persistent_string_promotion_gate_materialization_outcome_v1'
    for key in ('actual_boundary_tool_terminal_independently_verified_by_writer','history_rewritten','actual_guard_invoked','compiler_launch_authorized','proof_acceptance','full_port_complete'):assert outcome[key]is False,(name,key)
    if fault!='history_inode_replaced':
        now=paths['HISTORY'].stat();assert now.st_ino==history_initial.st_ino and now.st_mtime_ns==history_initial.st_mtime_ns
    assert paths['HISTORY'].read_bytes()==encoded(history)
    if (attempt/'outcome.json').exists():assert (attempt/'outcome.json').read_bytes()==stdout
    if code==0:
        assert outcome['fixed_outputs_complete']is True and outcome['gate_written']is True
        assert outcome['captured_input_count']==outcome['second_full_read_count']==outcome['final_identity_check_count']==len(final_pins)
        assert outcome['captured_input_bytes']==sum(len(Path(p).read_bytes())for p in final_pins)
        assert set(json.loads((attempt/'checked-input-refs.json').read_bytes()))==set(final_pins)
        for log in ('first-pass.jsonl','second-pass.jsonl'):
            rows=[json.loads(x)for x in(attempt/log).read_bytes().splitlines()];assert len(rows)==len(final_pins)and all(x['completed']is True for x in rows)
        assert events.count('fictional_prepare')==2 and events.count('fictional_materialize')==1
        assert paths['GATE'].read_bytes()==encoded(held['module']['materialize'].__globals__['json'].loads(paths['GATE'].read_bytes()))
    else:
        assert outcome['fixed_outputs_complete']is False
        assert outcome['error']is not None or outcome.get('persistence_error')is not None
        if fault not in('partial_gate_write','post_gate_persistence','occupied_gate','gate_race'):assert not paths['GATE'].exists()
    if fault=='source_hash':assert not attempt.exists()and outcome['failure_observation']is not None
    if fault=='occupied_attempt':assert (attempt/'occupied-sentinel').read_bytes()==b'preserve'and not(attempt/'outcome.json').exists()
    if fault=='second_hash_failure':
        assert outcome['failure_observation']is not None
        assert json.loads((attempt/'second-pass.jsonl').read_bytes().splitlines()[-1])['completed']is False
    if fault=='post_gate_persistence':assert outcome['gate_written']is True and paths['GATE'].exists()and not(attempt/'outcome.json').exists()
    if fault=='partial_gate_write':assert outcome['gate_written']is False and paths['GATE'].stat().st_size==11
    expected=not fault and mutation is None
    assert (code==0)==expected,(name,outcome)
    checks.append({'name':name,'expected_success':expected,'exit_code':code,'temporary_gate_exists':paths['GATE'].exists(),'fixed_outputs_complete':outcome['fixed_outputs_complete'],'full_return_flags_are_fictional_substitute_only':True,'captured_input_count':outcome['captured_input_count'],'second_full_read_count':outcome['second_full_read_count'],'error':outcome['error'],'persistence_error':outcome.get('persistence_error'),'injected':injected,'event_count':len(events)})

run_case('fictional success: unchanged main, two physical passes, late issuance, exact history and exclusive gate')
for fault in ('source_hash','request_hash','occupied_attempt','occupied_gate','prepare_refuses','prepare_short','prepare_changes_leaders','second_hash_failure','materialize_refuses','materialize_wrong_map','materialize_wrong_utc','materialize_wrong_args','materialize_wrong_ref','materialize_changes_history','history_inode_replaced','gate_race','partial_gate_write','post_gate_persistence'):
    run_case(fault,fault)
run_case('reject root boundary acceptance refusal',mutation=lambda p,b:b.update(actual_boundary_terminal_accepted=False))
run_case('reject original count disagreement',mutation=lambda p,b:p.update(input_count=2))
run_case('reject original complete count disagreement',mutation=lambda p,b:p.update(complete_input_count_with_history=3))
run_case('reject original byte census disagreement',mutation=lambda p,b:p.update(input_bytes_per_pass=999))
run_case('reject claimed preparation compiler authority',mutation=lambda p,b:p.update(compiler_launch_authorized=True))
result={'schema':'persistent_string_promotion_gate_writer_independent_fictional_lifecycle_v1','assembled_source':reference(H/'materialize.py',assembled),'source_additions':reference(H/'writer_additions.py',additions),'base_capture':reference(BASE,base),'assembler':reference(H/'build_source.py',build),'check_count':len(checks),'checks':checks,'all_passed':True,'unchanged_main_AST_sha256':sha(ast.dump(original_main,include_attributes=False).encode()),'source_scope':'exact final assembled source main and conserved physical helpers; temporary fictional paths and module source','substitutions':'Temporary paths/source hashes/sys.argv and explicitly fictional materializer source; narrow reader/writer fault wrappers. No actual production-positive acceptance.','actual_payloads_or_alias_read':False,'actual_scan_or_gate_or_guard_invoked':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
print(json.dumps(result,sort_keys=True,indent=2))
