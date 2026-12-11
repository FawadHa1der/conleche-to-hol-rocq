"""Independent retained-byte final-boundary review; never issues a gate or command.

Source-only procedure: actual root authorization and retained actual collections
are separate inputs. This module never scans processes, issues gates, or spawns jobs.
"""
import ast
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import sys
import traceback

ROOT=Path('/workspace/conleche-to-hol-rocq');C=ROOT/'verification/cloud';E=C/'evidence'
HERE=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-final-boundary-review-source-v6')
SELF=HERE/'review.py';CAPSULE=Path('/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-final-boundary-review-root-capsule-v8.json')
ROOT_REVIEW=Path('/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-final-boundary-review-root-source-review-v6.json')
OUT=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-final-boundary-review-v8')
REPORT=OUT/'independent-final-boundary-review.json'
GATE=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-bindings-v7/root-one-shot-gate.json')
REVIEWER='v8_materializer_peer'
OUTER=E/'hol-remaining100-success-portable-outer-source-v2/launcher.py'
OUTER_SHA='cb31fb0263a0e8b24e2d5c65227a7de9fbbfea5a42636210b41889c73c829780'
SOURCES={'outer':(Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-portable-outer-source-v2/launcher.py'),'cb31fb0263a0e8b24e2d5c65227a7de9fbbfea5a42636210b41889c73c829780'),
'capture':(Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-final-boundary-review-source-v5/canonical_capture.py'),'7453207d8d8939fd809dc0347963d9734e153dae2edabb8ecc4769aee51c51c4'),
'builder':(Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-builder-source-v7/materialize_boundary.py'),'428479310665bb196248277517a1f689094603b645132fd2056188c3db226f2d'),
'post':(Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py'),'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3'),
'collector':(Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-final-absence-source-v6/collector.py'),'39ac29853c0eb91635a20469e5d3fb5fa03f35917bd2eb037ab5ae770c5a8266'),
'scan_template':(Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-final-absence-source-v6/command-template.json'),'e5c7ba843329f498362bd815e9686ddd4cdb8816b469b84c5f5644c75d88182c'),
'preparation':(Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-source-v8/prepare.py'),'ffc406b39946977a52a1b3e370bee871b35c5074d588979a54d1e683b3a73f15'),
'preparation_template':(Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-source-v8/command-template.json'),'4281a7c422848549fade921553e5e5a7cf2e90aea0766701f4ea73c1703d9ff2'),
'preparation_contract':(Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-source-v8/terminal-collection-contract.json'),'bdf3b0b4c31528b81caee24ddb940a3018f6fdd4f0779351bd82571122a45bf0'),
'preparation_acceptance_contract':(Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-acceptance-contract-v9.json'),'c1ee8589d378819348a9ef8636e57e041a3674981dcb237ee54c0b80541fb231'),
'preparation_clarification':(Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-source-clarification-v1.json'),'f16935c5e1c4d0d365116e60874370fa9d10f1d7b3d3c19e4beaa2ec0ec75b7f')}
BOOTSTRAP_SOURCES={
 str(E/'hol-remaining100-success-portable-source-v2/worker.py'):'7168d6004360732d37a0f91d2bc3fab5d7e97e53816bb30b88aef0118d5ecab2',
 str(E/'guard-hol-remaining100-completed-audit-v3.py'):'78662532b88691c4624dbd4f79e421cf3078fb819d2d102100dd5e5a4738d902',
 str(C/'linux_job.py'):'d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6',
}
REQUIRED_CONTROL_PINS={'/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-boundary-preparation-failure-root-disposition-v1.json': 'bfedf2af899c9d79dc4b191d7ef55a047ada027b71b98bf22caa7702b39130b4', '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-boundary-preparation-root-actual-acceptance-v1.json': 'dc76e7eabb2e5d3db4bfa6b3785992f388366ebdb96f297dd9fbfb4031a53e80', '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-boundary-builder-root-source-review-v7.json': '054d13424e98471c11ba4c73a3cd4b3f4d17ace1e062a6703d33b63bd781daf0', '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-final-absence-root-source-review-v6.json': '898cc35d82679aaffcc5a79a75dbc7ce1c89eb5143f41a9f50362ed14689fc3a'}
ROOT_PREPARATION_ACCEPTANCE=Path('/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json')
PREPARATION_ACCEPTANCE_FIELDS='schema issuer recorded_utc checked_files preparation_result history tool_terminal_collection actual_tool_session actual_tool_terminal_collected actual_tool_terminal_exit_code actual_full_preparation_accepted exact_reviewed_dispatch_and_full_collection_verified both_complete_input_pass_journals_verified input_count input_bytes_per_pass complete_input_count_with_history independent_actual_boundary_review_accepted independent_physical_reread_performed_by_root_metadata_helper current_process_absence_observed ordinary_proof_or_audit_command_job_created gate_issued compiler_launch_authorized proof_acceptance full_port_complete'
CAPSULE_FIELDS='schema issuer recorded_utc source root_source_review input_refs original_binding original_preparation preparation_collection preparation_outcome scan_activation scan_collection scan_outcome scan_raw final_absence all_relevant_controls_listed no_intervening_command_jobs actual_review_authorized proof_acceptance full_port_complete'
SCAN_SCHEMA='persistent_string_promotion_final_absence_actual_tool_terminal_collection_v1'
SCAN_OUTCOME_FIELDS='schema issuer started_utc finished_utc source root_activation prepared_result status raw_scan_available raw_scan files absence_validated actual_preparation_revalidated command_child_spawned compiler_launch_authorized proof_acceptance full_port_complete error traceback'
MIN_HEADROOM=11*2**30

def need(value,message):
    if not value:raise ValueError(message)
def exact(value,fields,label):need(type(value)is dict and set(value)==set(fields.split()if type(fields)is str else fields),label+' exact fields')
def sha(raw):return hashlib.sha256(raw).hexdigest()
def ref(path,digest):return {'path':str(path),'sha256':digest}
def source_ref(name):return ref(*SOURCES[name])
def utc():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def encode(value):return (json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def envelope(value):return (json.dumps(value,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()
def save(name,value):
    raw=encode(value)
    with(OUT/name).open('xb')as f:f.write(raw);f.flush();os.fsync(f.fileno())
    return ref(OUT/name,sha(raw))
def integer(value,label):need(type(value)is int and value>=0,label+' primitive nonnegative integer');return value

def load_sources():
    raw=OUTER.read_bytes();need(sha(raw)==OUTER_SHA,'fixed canonical-reader bootstrap')
    ns={'Path':Path,'os':os,'stat':stat,'hashlib':hashlib,'re':re}
    tree=ast.parse(raw);nodes=[n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name in ('require','checked')]
    need(len(nodes)==2,'exact checked-reader bootstrap definitions')
    exec(compile(ast.Module(body=nodes,type_ignores=[]),str(OUTER),'exec',dont_inherit=True,optimize=0),ns)
    checked=ns['checked'];modules={};raws={}
    for name,(path,digest)in SOURCES.items():
        raw=checked(path,digest);raws[str(path)]=raw
        if path.suffix=='.py':
            scope={'__name__':'_independent_boundary_'+name,'__file__':str(path)}
            exec(compile(raw,str(path),'exec',dont_inherit=True,optimize=0),scope);modules[name]=scope
        else:modules[name]=json.loads(raw)
    for p,d in BOOTSTRAP_SOURCES.items():raws[p]=checked(Path(p),d)
    h=modules['outer']['helpers']()
    return modules,h,checked,raws

class Retained:
    def __init__(self,pins,buffers,parser):self.pins,self.buffers,self.parser=pins,buffers,parser
    def raw(self,value):
        exact(value,'path sha256','retained descriptor');p,d=value['path'],value['sha256']
        need(self.pins.get(p)==d,'descriptor outside complete independent map: '+str(p))
        raw=self.buffers[p];need(type(raw)is bytes and sha(raw)==d,'retained bytes changed');return raw
    def doc(self,value):return self.parser(self.raw(value))
    def at(self,path):return self.doc(ref(path,self.pins[str(path)]))

def capsule_pins(capsule,capsule_sha,source_sha,modules):
    exact(capsule,CAPSULE_FIELDS,'independent root capsule')
    b=modules['builder'];need(capsule['schema']=='persistent_string_promotion_final_boundary_review_capsule_v1'and capsule['issuer']=='root','root capsule schema')
    b['utc'](capsule['recorded_utc']);b['false'](capsule)
    for k in ('all_relevant_controls_listed','no_intervening_command_jobs','actual_review_authorized'):need(capsule[k]is True,'root capsule assertion '+k)
    need(capsule['source']==ref(SELF,source_sha),'exact independent reviewer source')
    need(capsule['root_source_review']['path']==str(ROOT_REVIEW),'fixed independent source clearance path')
    pins=modules['capture']['validate_map'](capsule['input_refs'])
    need(str(CAPSULE)not in pins and str(REPORT)not in pins and str(GATE)not in pins,'no capsule/report/gate self-hash cycle')
    need(all(not Path(p).is_relative_to(OUT)for p in pins),'future peer outputs cannot be capture inputs')
    for name in ('source','root_source_review','original_binding','original_preparation','preparation_collection','preparation_outcome','scan_activation','scan_collection','scan_outcome','scan_raw','final_absence'):
        value=b['descriptor'](capsule[name]);need(pins.get(value['path'])==value['sha256'],'missing exact capsule anchor '+name)
    for p,d in SOURCES.values():need(pins.get(str(p))==d,'missing fixed review dependency '+str(p))
    for p,d in {**BOOTSTRAP_SOURCES,**REQUIRED_CONTROL_PINS}.items():need(pins.get(p)==d,'missing exact required source/control '+p)
    need(str(ROOT_PREPARATION_ACCEPTANCE)in pins,'future exact root preparation acceptance must be capsule-bound')
    pins[str(CAPSULE)]=capsule_sha
    need(len(pins)<16384,'one input slot must remain for the future peer report')
    return pins

def source_clearance(review,source_sha,pins,modules):
    b=modules['builder']
    need(review['issuer']=='root'and review['source_review_passed']is True and review['blocking_findings']==[],'root independent-source clearance')
    need(review['execution_authorization']is False and review.get('compiler_launch_authorized',False)is False,'source review is not operational authorization');b['false'](review)
    required={str(SELF):source_sha,**{str(p):d for p,d in SOURCES.values()},**BOOTSTRAP_SOURCES}
    need(type(review['checked_files'])is dict and all(review['checked_files'].get(p)==d for p,d in required.items()),'source clearance omits exact implementation')
    need(all(pins.get(p)==d for p,d in review['checked_files'].items()),'complete source clearance closure omitted from final map')

def actual_collection(value,expected_schema,template,activation_sha,outcome,post):
    need(value['schema']==expected_schema,'exact actual tool collection schema')
    argv=list(template['argv']);need(len(argv)==9 and argv[-1]is None,'reviewed nine-argument template')
    argv[-1]=activation_sha
    adapted=dict(value);adapted['schema']='hol_remaining100_completed_audit_actual_tool_terminal_collection_v1'
    post['validate_collection'](adapted,argv,outcome)

def observation(row,path,digest,buffers,preparation,inventory=None):
    exact(row,'path expected_sha256 bytes_observed observed_sha256 completed identity ancestors error','complete preparation read observation')
    need(row['path']==path and row['expected_sha256']==row['observed_sha256']==digest and row['completed']is True and row['error']is None,'successful full root read observation')
    identity=row['identity'];exact(identity,preparation['IDENTITY_KEYS'],'root leaf identity')
    for k,v in identity.items():integer(v,'root identity '+k)
    need(stat.S_ISREG(identity['mode'])and identity['nlink']==1 and identity['size']==len(buffers[path])<=256*2**20,'bounded exclusive root leaf')
    need(integer(row['bytes_observed'],'root read bytes')==identity['size'],'complete root read length')
    ancestors=row['ancestors'];need(type(ancestors)is dict and set(ancestors)=={str(p)for p in Path(path).parents},'complete canonical ancestor labels')
    for p,value in ancestors.items():
        exact(value,'mode dev ino nlink','root ancestor identity')
        for k,v in value.items():integer(v,'root ancestor '+k)
        need(stat.S_ISDIR(value['mode']),'root ancestor directory')
    if inventory is not None:need(encode(inventory)==encode({'path':path,'expected_sha256':digest,'identity':identity,'ancestors':ancestors}),'root read differs from captured inventory')

def verify_preparation_acceptance(capsule,original,collection,retained,modules):
    """Authenticate the exact future root acceptance through the existing capsule map."""
    value=retained.at(ROOT_PREPARATION_ACCEPTANCE);p=modules['preparation'];same=modules['post']['same']
    exact(value,PREPARATION_ACCEPTANCE_FIELDS,'root actual preparation acceptance v2')
    need(value['schema']=='persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2'and value['issuer']=='root','exact root actual preparation acceptance schema')
    for k in ('actual_tool_terminal_collected','actual_full_preparation_accepted','exact_reviewed_dispatch_and_full_collection_verified','both_complete_input_pass_journals_verified'):
        need(value[k]is True,'complete root preparation assertion '+k)
    for k in ('independent_actual_boundary_review_accepted','independent_physical_reread_performed_by_root_metadata_helper','current_process_absence_observed','ordinary_proof_or_audit_command_job_created','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'):
        need(value[k]is False,'limited root preparation acceptance scope '+k)
    need(type(value['actual_tool_terminal_exit_code'])is int and value['actual_tool_terminal_exit_code']==0,'actual accepted primitive exit zero')
    session=value['actual_tool_session'];need(session is None or(type(session)is int and session>0),'actual accepted synchronous or positive primitive session')
    need(same(session,collection['session_id']),'accepted session must equal independently verified actual collection')
    expected={'preparation_result':capsule['original_preparation'],'history':original['history_ref'],'tool_terminal_collection':capsule['preparation_collection']}
    need(type(value['checked_files'])is dict and all(retained.pins.get(path)==digest for path,digest in value['checked_files'].items()),'complete root acceptance evidence map must be retained')
    for key,descriptor in expected.items():
        need(same(value[key],descriptor)and value['checked_files'].get(descriptor['path'])==descriptor['sha256'],'accepted exact preparation anchor '+key)
        retained.raw(descriptor)
    need(len(original['complete_input_refs'])==p['EXPECTED_FILES']+1,'accepted preparation adds exactly one generated history entry')
    for key,count in [('input_count',p['EXPECTED_FILES']),('input_bytes_per_pass',p['EXPECTED_BYTES']),('complete_input_count_with_history',p['EXPECTED_FILES']+1)]:
        need(integer(value[key],key)==count,'root acceptance exact verified census '+key)
    need(p['utc_time'](collection['recorded_utc'])<=p['utc_time'](value['recorded_utc'])<=p['utc_time'](capsule['recorded_utc']),'root acceptance follows actual preparation terminal and precedes capsule')
    return value

def verify_preparation(capsule,retained,modules,identities):
    p=modules['preparation'];post=modules['post'];contract=modules['preparation_contract']
    outcome=retained.doc(capsule['preparation_outcome']);collection=retained.doc(capsule['preparation_collection'])
    need(capsule['preparation_outcome']['path']==contract['outcome_path']and capsule['preparation_collection']['path']==contract['collection_path'],'fixed actual preparation collection/outcome')
    exact(outcome,contract['successful_outcome_fields'],'successful preparation outcome')
    need(outcome['schema']==contract['outcome_schema'],'preparation outcome schema')
    for k in ('error','traceback','failure_observation'):need(outcome[k]is None,'failed preparation cannot be accepted '+k)
    for k in ('full_production_prepare_returned','fixed_outputs_complete'):need(outcome[k]is True,'complete actual preparation '+k)
    for k in ('gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'):need(outcome[k]is False,'preparation scope '+k)
    request_ref=outcome['root_request'];need(request_ref['path']==str(p['REQUEST']),'fixed preparation request')
    request=retained.doc(request_ref);p['exact'](request,p['REQUEST_FIELDS'],'retained actual root request')
    need(request['schema']=='persistent_string_promotion_boundary_preparation_root_disposition_v1'and request['issuer']=='root','actual preparation root request schema')
    need(request['proof_acceptance']is False and request['full_port_complete']is False,'preparation request scope')
    need(request['source']==source_ref('preparation')and request['binding']==capsule['original_binding']==p['ref'](p['BINDING'],p['BINDING_SHA'])and request['materializer']==source_ref('builder'),'fixed actual preparation inputs')
    need(request['materializer_root_source_review']==p['ref'](p['MATERIALIZER_REVIEW'],p['MATERIALIZER_REVIEW_SHA'])and request['runner_root_source_review']['path']==str(p['RUNNER_REVIEW']),'exact root preparation source clearances')
    binding=retained.doc(capsule['original_binding']);original=retained.doc(capsule['original_preparation'])
    exact(binding,p['BINDING_FIELDS'],'actual original binding');exact(original,p['PREPARATION_FIELDS'],'actual original preparation')
    need(original['complete_input_refs']=={**binding['input_refs'],original['history_ref']['path']:original['history_ref']['sha256']},'original preparation adds only its exact history')
    need(capsule['original_preparation']['path']==str(p['DEST']/'preparation-result.json')and original['history_ref']['path']==str(p['DEST']/'post-disposition-history.json'),'fixed original preparation and history paths')
    runner_review=retained.doc(request['runner_root_source_review']);builder_review=retained.doc(request['materializer_root_source_review'])
    p['source_review'](runner_review,{str(p['SELF']):SOURCES['preparation'][1],str(p['MATERIALIZER']):SOURCES['builder'][1],str(p['MATERIALIZER_REVIEW']):p['MATERIALIZER_REVIEW_SHA']},'actual preparation runner')
    p['source_review'](builder_review,{str(p['MATERIALIZER']):SOURCES['builder'][1]},'actual materializer')
    p['request_chronology'](request,binding,runner_review,builder_review,outcome['started_utc'])
    expected_args=[str(p['SELF']),SOURCES['preparation'][1],request_ref['sha256']]
    need(outcome['source_arguments']==expected_args,'exact preparation source arguments')
    actual_collection(collection,contract['collection_schema'],modules['preparation_template'],request_ref['sha256'],outcome,post)
    need(retained.raw(capsule['preparation_outcome'])==envelope(outcome),'successful persisted preparation envelope equals complete stdout')
    need(p['utc_time'](outcome['started_utc'])<=p['utc_time'](outcome['finished_utc'])<=p['utc_time'](collection['recorded_utc']),'preparation collection chronology')
    pins=binding['input_refs'];need(type(pins)is dict and len(pins)==p['EXPECTED_FILES'],'original fixed preparation map count')
    total=sum(len(retained.raw(ref(path,digest)))for path,digest in pins.items())
    need(total==p['EXPECTED_BYTES'],'complete original preparation byte census')
    for key in ('captured_input_count','second_full_read_count','final_identity_check_count'):need(integer(outcome[key],key)==len(pins),'complete actual preparation counts')
    need(integer(outcome['captured_input_bytes'],'captured input bytes')==total,'actual complete preparation bytes')
    files=outcome['files'];exact(files,contract['successful_file_keys'],'all successful preparation artifacts')
    expected_names={'source_arguments':'source-arguments.json','declared_input_refs':'declared-input-refs.json','inventory':'input-inventory.json','metadata_capture':'metadata-capture.json','first-pass.jsonl':'first-pass.jsonl','second-pass.jsonl':'second-pass.jsonl','checked_input_refs':'checked-input-refs.json'}
    for k,name in expected_names.items():need(files[k]['path']==str(p['ATTEMPT']/name),'fixed preparation artifact '+k);retained.raw(files[k])
    need(files['preparation_result']==capsule['original_preparation']and files['history']==original['history_ref'],'exact actual preparation outputs')
    need(outcome['declared_input_refs']==files['declared_input_refs']and retained.doc(files['declared_input_refs'])==pins==retained.doc(files['checked_input_refs']),'complete root declared/checked maps')
    inventory=retained.doc(files['inventory']);need(type(inventory)is dict and set(inventory)==set(pins),'complete root physical inventory')
    first=retained.raw(files['first-pass.jsonl']);need(first==retained.raw(files['second-pass.jsonl']),'complete first/second root read journals agree')
    rows=[post['strict_json'](line)for line in first.splitlines()];need(len(rows)==len(pins),'complete root read journal count')
    for path,row in zip(sorted(pins),rows):
        observation(row,path,pins[path],retained.buffers,p,inventory[path])
        need(identities[path]==row['identity'],'original root leaf identity changed before independent capture')
    arguments=retained.doc(files['source_arguments']);exact(arguments,'argv source bootstrap_source_observation proof_acceptance full_port_complete','root preparation arguments')
    need(arguments['argv']==expected_args and arguments['source']==source_ref('preparation')and arguments['proof_acceptance']is False and arguments['full_port_complete']is False,'root actual source argument record')
    observation(arguments['bootstrap_source_observation'],str(p['SELF']),SOURCES['preparation'][1],retained.buffers,p)
    metadata=retained.doc(files['metadata_capture']);expected=[source_ref('preparation'),request_ref,request['runner_root_source_review'],request['materializer_root_source_review'],capsule['original_binding'],source_ref('builder')]
    need(type(metadata)is list and len(metadata)==len(expected),'complete preparation metadata read sequence')
    for row,value in zip(metadata,expected):observation(row,value['path'],value['sha256'],retained.buffers,p)
    verify_preparation_acceptance(capsule,original,collection,retained,modules)
    return binding,original,collection

def replay_preparation(binding,original,retained,modules):
    builder=modules['builder'];same=modules['post']['same']
    need(all(retained.pins.get(p)==d for p,d in binding['input_refs'].items()),'expanded map must retain every original input')
    history_ref=builder['descriptor'](original['history_ref']);retained.raw(history_ref)
    expanded={**binding,'input_refs':dict(retained.pins)}
    returned=builder['prepare'](expanded,retained.buffers)
    need(type(returned)is tuple and len(returned)==7,'full production prepare return')
    prepared,memory,checked,legacy,plan,base,previous=returned
    need(set(prepared)==set(original),'complete preparation fields preserved')
    for key in original:
        need(same(prepared[key],dict(retained.pins)if key=='complete_input_refs'else original[key]),'full preparation changed original field '+key)
    need(same(prepared['complete_input_refs'],dict(retained.pins))and same(dict(memory.pins),dict(retained.pins)),'production preparation cannot introduce unchecked leaves')
    need(retained.raw(history_ref)==builder['encode'](prepared['history']),'exact unchanged returned history bytes')
    return prepared,checked,legacy,base

def verify_scan(capsule,original,prepared,retained,modules,h,checked,legacy,observed_utc):
    collector=modules['collector'];recovery=checked['recovery'];same=recovery['same']
    outcome=retained.doc(capsule['scan_outcome']);collection=retained.doc(capsule['scan_collection']);raw=retained.doc(capsule['scan_raw']);absence=retained.doc(capsule['final_absence'])
    exact(outcome,SCAN_OUTCOME_FIELDS,'successful final scan outcome')
    need(capsule['scan_outcome']['path']==str(collector['OUT']/'outcome.json')and capsule['scan_raw']['path']==str(collector['OUT']/'raw-scan.json')and capsule['final_absence']['path']==str(collector['OUT']/'root-one-shot-absence.json'),'fixed final scan outputs')
    need(outcome['schema']=='persistent_string_promotion_final_absence_collector_outcome_v1'and outcome['issuer']=='root'and outcome['status']=='absence_validated_not_proof_accepted','successful final scan scope')
    for k in ('raw_scan_available','absence_validated'):need(outcome[k]is True,'complete actual scan '+k)
    for k in ('actual_preparation_revalidated','command_child_spawned','compiler_launch_authorized','proof_acceptance','full_port_complete'):need(outcome[k]is False,'scan authority '+k)
    need(outcome['error']is None and outcome['traceback']is None,'failed actual scan')
    need(outcome['source']==source_ref('collector')and outcome['root_activation']==capsule['scan_activation']and outcome['prepared_result']==capsule['original_preparation'],'exact final scan source and root bindings')
    need(outcome['files']=={'raw_scan':capsule['scan_raw'],'absence':capsule['final_absence']}and same(outcome['raw_scan'],raw),'complete untouched actual raw scan')
    activation=retained.doc(capsule['scan_activation']);need(capsule['scan_activation']['path']==str(collector['ACTIVATION']),'fixed final scan activation')
    descriptor=collector['validate_activation'](activation,SOURCES['collector'][1],lambda p,d:retained.raw(ref(p,d)),modules['post']['strict_json'],recovery,recovery['utc'](outcome['started_utc']))
    need(descriptor==capsule['original_preparation'],'scan activated the accepted original preparation')
    collector['validate_prepared'](original,h,recovery,legacy)
    actual_collection(collection,SCAN_SCHEMA,modules['scan_template'],capsule['scan_activation']['sha256'],outcome,modules['post'])
    need(retained.raw(capsule['scan_outcome'])==envelope(outcome),'successful persisted scan envelope equals complete stdout')
    exact(raw,'started_utc finished_utc groups observations members errors disappeared','complete actual raw scan')
    need(type(raw['observations'])is list,'raw scan observations')
    for row in raw['observations']:
        exact(row,'pid pgrp start_ticks state raw_stat','strict guard row')
        need(same(h['parse_fresh_proc_stat'](str(row['pid']),row['raw_stat']),row),'strict fresh raw stat reparse')
    expected={**raw,'schema':collector['ABSENCE_SCHEMA'],'issuer':'root','leaders':prepared['leaders'],'required_absent_pids':prepared['required_absent_pids'],'proof_acceptance':False,'full_port_complete':False}
    need(same(absence,expected),'exact full thirteen-field absence projection')
    acceptance=retained.at(ROOT_PREPARATION_ACCEPTANCE)
    times=[acceptance['recorded_utc'],activation['issued_utc'],outcome['started_utc'],raw['started_utc'],raw['finished_utc'],outcome['finished_utc'],collection['recorded_utc'],capsule['recorded_utc'],observed_utc]
    need(all(recovery['utc'](a)<=recovery['utc'](b)for a,b in zip(times,times[1:])),'complete scan and independent observation chronology')
    recovery['validate_absence'](absence,prepared['leaders'],prepared['required_absent_pids'],recovery['utc'](prepared['latest_history_utc']),recovery['utc'](observed_utc),legacy,collector['ABSENCE_SCHEMA'])
    return absence

def boundary_record(capsule,prepared,base,pins,recorded_utc,recovery):
    baseline=base['predecessors']['preservation2664'];baseline_ref=ref(baseline['absence'],baseline['pins'][baseline['absence']])
    anchors={'root_auditor_disposition':prepared['history']['root_disposition'],'historical_baseline':baseline_ref,'post_disposition_history':prepared['history_ref'],'final_root_absence':capsule['final_absence']}
    for value in anchors.values():need(pins.get(value['path'])==value['sha256'],'complete final report map omits anchor')
    report={'schema':'persistent_string_promotion_v7_independent_final_boundary_review_v1','reviewer':REVIEWER,'recorded_utc':recorded_utc,
      'scope':'complete_post_disposition_serial_boundary_only_not_compiler_or_proof_acceptance',
      'actual_boundary_review_passed':True,'blocking_findings':[],'checked_files':dict(pins),**anchors,
      'all_jobs_since_disposition_listed':True,'all_command_receipts_listed':True,'complete_leader_and_control_union_verified':True,
      'raw_absence_reparsed':True,'failed_generations_preserved_and_unusable':True,
      'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
    recovery['exact'](report,recovery['BOUNDARY_KEYS'],'exact nineteen-field independent final report')
    need(len(report)==19 and str(REPORT)not in pins and str(GATE)not in pins,'no report/gate hash cycle')
    return report

COMPACT_METADATA_ROOT = OUT
COMPACT_METADATA_ARGUMENTS = frozenset(('physical-capture.json',))

def compact_metadata_bytes(value):
    return (json.dumps(value, sort_keys=True, separators=(',', ':'),
                       allow_nan=False) + '\n').encode()

def save_compact_metadata(path, value):
    need((type(path) is str or isinstance(path, Path)) and
         str(path) in COMPACT_METADATA_ARGUMENTS,
         'only exact allowlisted fresh compact metadata arguments')
    path = COMPACT_METADATA_ROOT / path
    raw = compact_metadata_bytes(value)
    with path.open('xb') as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    return ref(path, hashlib.sha256(raw).hexdigest())

def main():
    owned=False;capture=None;files={};code=1
    outcome={'schema':'persistent_string_promotion_final_boundary_review_outcome_v1','reviewer':REVIEWER,'started_utc':utc(),'finished_utc':None,
      'source':None,'capsule':None,'status':'failed','files':files,'full_production_prepare_replayed':False,
      'actual_preparation_and_scan_terminals_verified':False,'two_complete_independent_reads':False,
      'headroom_admitted_for_review_only':False,'gate_issued':False,'command_child_spawned':False,
      'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False,'error':None,'traceback':None}
    try:
        need(len(sys.argv)==3,'source SHA and root capsule SHA required');source_sha,capsule_sha=sys.argv[1:]
        modules,h,checked,source_raw=load_sources();checked(SELF,source_sha);outcome['source']=ref(SELF,source_sha)
        bootstrap=modules['capture']['Capture']({str(CAPSULE):capsule_sha});capsule_raw=bootstrap.read_all()[str(CAPSULE)]
        need(len(capsule_raw)<=64*2**20,'root capsule JSON bound');capsule=modules['post']['strict_json'](capsule_raw)
        pins=capsule_pins(capsule,capsule_sha,source_sha,modules);outcome['capsule']=ref(CAPSULE,capsule_sha)
        review_raw=checked(ROOT_REVIEW,capsule['root_source_review']['sha256']);review=modules['post']['strict_json'](review_raw)
        source_clearance(review,source_sha,pins,modules)
        t=modules['builder']['utc'];need(t(review['recorded_utc'])<=t(capsule['recorded_utc'])<=t(outcome['started_utc']),'root source/capsule chronology')
        OUT.mkdir(exist_ok=False);owned=True
        resources=h['memory_sample']();files['resources']=save('resources.json',resources)
        need(type(resources['effective_headroom_bytes'])is int and resources['effective_headroom_bytes']>=MIN_HEADROOM,'existing11GiB review headroom admission')
        outcome['headroom_admitted_for_review_only']=True
        capture=modules['capture']['Capture'](pins);buffers=capture.read_all()
        need(buffers[str(CAPSULE)]==capsule_raw and buffers[str(ROOT_REVIEW)]==review_raw,'root control bytes changed before capture')
        for p,raw in source_raw.items():need(buffers[p]==raw,'authenticated reviewer dependency changed')
        retained=Retained(pins,buffers,modules['post']['strict_json'])
        binding,original,preparation_collection=verify_preparation(capsule,retained,modules,capture.identities)
        prepared,checked_modules,legacy,base=replay_preparation(binding,original,retained,modules);outcome['full_production_prepare_replayed']=True
        verify_scan(capsule,original,prepared,retained,modules,h,checked_modules,legacy,utc())
        need(t(preparation_collection['recorded_utc'])<=t(retained.doc(capsule['scan_outcome'])['started_utc']),'actual scan must follow collected full preparation')
        outcome['actual_preparation_and_scan_terminals_verified']=True
        physical=capture.reread_all();physical['final_identity_closure']=capture.finish();outcome['two_complete_independent_reads']=True
        recorded=utc();verify_scan(capsule,original,prepared,retained,modules,h,checked_modules,legacy,recorded)
        report=boundary_record(capsule,prepared,base,pins,recorded,checked_modules['recovery']);report_raw=encode(report)
        need(len(pins)+1<=16384 and len(report_raw)<=256*2**20 and capture.total+len(report_raw)<=2*2**30,'unchanged final gate input caps including report')
        files['physical_capture']=save_compact_metadata('physical-capture.json',physical)
        files['review_result']=save('review-result.json',{'recorded_utc':recorded,'complete_checked_file_count':len(pins),'complete_checked_bytes':capture.total,
          'leaders':prepared['leaders'],'required_absent_pids':prepared['required_absent_pids'],'post_disposition_sessions':prepared['post_disposition_sessions'],
          'full_production_prepare_replayed':True,'actual_preparation_and_scan_terminals_verified':True,'gate_issued':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False})
        files['independent_review']=save(REPORT.name,report)
        outcome['status']='complete_independent_boundary_review_passed_not_compiler_or_proof_acceptance';code=0
    except BaseException as error:
        outcome.update(error={'type':type(error).__name__,'message':str(error)},traceback=traceback.format_exc())
        if owned and capture is not None:
            try:files['capture_failure']=save('capture-failure.json',{'input_refs':dict(capture.pins),'leaf_identities':capture.identities,'parent_identities':capture.parents,'first_reads':capture.first_reads,'second_reads':capture.second_reads,'closures':capture.closures,'failures':capture.failures,'proof_acceptance':False,'full_port_complete':False})
            except BaseException as persistence:outcome['failure_persistence_error']={'type':type(persistence).__name__,'message':str(persistence)}
    outcome['finished_utc']=utc()
    if owned:
        try:
            with(OUT/'outcome.json').open('xb')as f:f.write(envelope(outcome));f.flush();os.fsync(f.fileno())
        except BaseException as error:outcome.update(status='failed',persistence_error={'type':type(error).__name__,'message':str(error)});code=1
    print(envelope(outcome).decode(),end='');return code

if __name__=='__main__':raise SystemExit(main())
