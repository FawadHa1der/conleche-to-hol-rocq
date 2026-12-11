"""Finite operational recovery-lane checks. No compiler, scan or dispatch here.

The checked V7 outer supplies its preserved V6 predicates and exact-buffer pure
modules. This module may read only the root gate's finite pinned metadata map.
It never treats source review, a capture result or an auditor disposition as
compiler authority; only the separate root one-shot gate selects a serial slot.
"""
import datetime
import hashlib
import json
from pathlib import PurePosixPath as Path
import re

ROOT = '/workspace/conleche-to-hol-rocq'
CLOUD = ROOT + '/verification/cloud'
E = CLOUD + '/evidence'
PYTHON = '/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
PYTHON_SHA = 'fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'
FIXED = {
 'post': (E+'/hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py','35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3'),
 'post_contract': (E+'/hol-remaining100-completed-audit-post-source-v2/CONTRACT.md','df4afe5028b36e6641548e3d43dd8308c4da677fff464bbe4bc45137fae5c061'),
 'post_root': (CLOUD+'/hol-remaining100-completed-audit-post-root-source-review-v2.json','22e3ae90a22bad39fed519ddbbd9cb74e9ed4be1fb0c7ddc5a17ba97c53cea37'),
 'capture': (E+'/hol-remaining100-completed-audit-post-capture-source-v2/capture.py','9edcbffa5b4b3e8fb6b82f2a979a614c5701cd0a0e70c336cd076d86e43c9398'),
 'capture_loader': (E+'/hol-remaining100-completed-audit-post-capture-source-v2/exact-buffer-loader.py','5dc300def1b99075e290edea71f1234244da1e1d5259e72943f9dcb53abb4bad'),
 'peer': (E+'/hol-remaining100-completed-audit-post-capture-source-v2/actual-peer-contract.py','cecc6f5d7411360bbdab66878b6b3ecdc483088f4e403e5a49352f283bcea6d3'),
 'capture_root': (CLOUD+'/hol-remaining100-completed-audit-post-capture-root-source-review-v2.json','cb0f30e5604b46650282973cabf6e6655f506d131fad351abdb28ef692385631'),
 'capture_peer': (CLOUD+'/hol-remaining100-completed-audit-post-capture-independent-source-review-v2.json','30cace0ab856ebf372f9cfdeef41f2ad8bd040783370cdde0876d8acb80283e5'),
 'audit_guard': (E+'/guard-hol-remaining100-completed-audit-v3.py','78662532b88691c4624dbd4f79e421cf3078fb819d2d102100dd5e5a4738d902'),
 'audit_recipe': (CLOUD+'/hol-remaining100-completed-audit-launch-recipe-v3.json','629332842e186ddaf4fd8f42878548f6e8ee55b94a97df2273356722f646862b'),
 'finalizer': (E+'/finalize-hol-completed-audit-root-v2.py','a60cd81b13389496e7f76b0fcc0067334ea74c2e75fdfd781a6e836db6a0cd6e'),
}
GATE_KEYS = set('''schema issuer issued_utc one_shot serial_slot_assigned all_intervening_jobs_listed
all_command_receipts_listed plan base_plan guard launcher recipe_sha256 expected_request_sha256 concrete_recipe
command_argv resource_contract destinations source_root_review source_peer_review input_refs auditor_bundle
post_disposition_history fresh_root_absence independent_boundary_review proof_acceptance full_port_complete'''.split())
BUNDLE_KEYS = set('''capture_plan capture_plan_review capture_summary capture_collection post_inputs
root_observation validator_result actual_peer root_disposition post_peer_absence'''.split())
DISPOSITION_KEYS = set('''schema issuer recorded_utc status scope source_contract validator validator_result
root_evidence_observation independent_actual_review tool_collection outer_outcome concrete_bindings root_activation
linux_job_receipt auditor_admission auditor_report recovery_certificate post_terminal_absence all_jobs_since_audit_listed
later_jobs original_transport_gap_preserved original_tool_terminal_collected original_parent_exit_reobserved
new_audit_tool_terminal_collected new_audit_tool_exit_code compiler_launch_authorized proof_acceptance full_port_complete'''.split())
BOUNDARY_KEYS = set('''schema reviewer recorded_utc scope actual_boundary_review_passed blocking_findings checked_files
root_auditor_disposition historical_baseline post_disposition_history final_root_absence
all_jobs_since_disposition_listed all_command_receipts_listed complete_leader_and_control_union_verified
raw_absence_reparsed failed_generations_preserved_and_unusable compiler_launch_authorized proof_acceptance full_port_complete'''.split())


def need(value, message):
    if not value: raise ValueError(message)


def exact(value, names, label):
    names = set(names.split()) if type(names) is str else set(names)
    need(type(value) is dict and set(value) == names, label + ': exact fields')


def nat(value, label, positive=False):
    need(type(value) is int and value >= (1 if positive else 0), label + ': primitive integer')
    return value


def utc(value):
    need(type(value) is str, 'UTC timestamp text')
    result = datetime.datetime.fromisoformat(value)
    need(result.utcoffset() == datetime.timedelta(0), 'UTC timestamp required')
    return result


def same(a,b):
    if type(a) is not type(b): return False
    if type(a) is dict: return a.keys()==b.keys() and all(same(a[k],b[k]) for k in a)
    if type(a) is list: return len(a)==len(b) and all(same(x,y) for x,y in zip(a,b))
    return a==b


def ref(value):
    exact(value, 'path sha256', 'descriptor')
    p,h=value['path'],value['sha256']
    need(type(p) is str and p.startswith('/') and p!='/' and '\x00' not in p and '\\' not in p
         and str(Path(p))==p and all(s not in ('','.','..') for s in p[1:].split('/')), 'canonical descriptor')
    need(type(h) is str and re.fullmatch('[0-9a-f]{64}',h) is not None, 'SHA256 descriptor')
    return value


def fixed(name):
    p,h=FIXED[name]; return {'path':p,'sha256':h}


def flags(record, names=('proof_acceptance','full_port_complete')):
    need(all(record[name] is False for name in names), 'record widens acceptance or authority')


class Inputs:
    def __init__(self, snapshot, bound, pins, parser):
        need(type(pins) is dict and 0<len(pins)<=8192, 'finite complete input map')
        for p,h in pins.items():
            ref({'path':p,'sha256':h})
            need(p.startswith(ROOT+'/') or p.startswith('/workspace/.proof-native/') or
                 p.startswith('/workspace/.proof-linux/') or (p==PYTHON and h==PYTHON_SHA), 'finite input path domain')
        self.snapshot,self.bound,self.pins,self.parser=snapshot,bound,pins,parser
        self.buffers={}
    def raw(self, descriptor):
        value=ref(descriptor);p,h=value['path'],value['sha256']
        need(self.pins.get(p)==h, 'read outside exact root input map: '+p)
        if p not in self.buffers:
            raw=self.bound.bind(p,h)
            need(type(raw) is bytes and len(raw)<=256*2**20, 'bounded complete input bytes')
            need(raw==self.snapshot.read(p,h), 'independent full initial reread differs')
            need(hashlib.sha256(raw).hexdigest()==h, 'input hash differs')
            self.buffers[p]=raw
            need(sum(map(len,self.buffers.values()))<=2*2**30, 'total input byte bound')
        return self.buffers[p]
    def doc(self, descriptor): return self.parser(self.raw(descriptor))
    def file(self,path,expected=None):
        p=str(path);h=self.pins.get(p) if expected is None else expected
        self.raw({'path':p,'sha256':h});return h
    def json(self,path,expected=None):
        p=str(path);h=self.pins.get(p) if expected is None else expected
        return self.doc({'path':p,'sha256':h})
    def lines(self,path):
        p=str(path);return iter(self.raw({'path':p,'sha256':self.pins[p]}).decode().splitlines(keepends=True))
    def all(self):
        for p,h in sorted(self.pins.items()): self.raw({'path':p,'sha256':h})


def source_reviews(inputs):
    for name in FIXED: inputs.raw(fixed(name))
    for key,schema in [('post_root','hol_remaining100_completed_audit_post_root_source_review_v2'),
                       ('capture_root','hol_remaining100_completed_audit_post_capture_root_source_review_v2')]:
        review=inputs.doc(fixed(key))
        if key=='capture_root':
            exact(review,'schema issuer recorded_utc source_review_passed blocking_findings checked_files independent_source_review execution_authorization proof_acceptance full_port_complete','capture source root review')
        else:
            exact(review,'''actual_terminal_capture_validator_peer_and_fresh_absence_still_required author_component_checks
                 blocking_findings capture_helper_and_actual_peer_schema_review_still_required checked_files compiler_launch_authorized
                 contract exact_disposition_fields execution_authorization full_actual_validator_executed full_port_complete
                 independent_component_checks independent_source_review issuer original_parent_exit_reobserved original_tool_terminal_collected
                 proof_acceptance recorded_utc root_initial_V7_route_restriction
                 root_read_full_validator_contract_delta_peer_and_corresponding_guard_auditor_sources schema scope source_review_passed validator''',
                 'post source root review')
        need(review['schema']==schema and review['issuer']=='root' and review['source_review_passed'] is True
             and same(review['blocking_findings'],[]), 'source root clearance')
        flags(review,('execution_authorization','proof_acceptance','full_port_complete'))
        need(type(review['checked_files']) is dict and bool(review['checked_files']), 'complete source checked map')
        for p,h in review['checked_files'].items(): inputs.raw({'path':p,'sha256':h})
        inputs.raw(review['independent_source_review'])
    capture_root=inputs.doc(fixed('capture_root'))
    need(same(capture_root['independent_source_review'],fixed('capture_peer')), 'capture peer identity')
    for name in ('capture','capture_loader','peer'):
        value=fixed(name);need(capture_root['checked_files'].get(value['path'])==value['sha256'],'capture clearance omits implementation')


def bundle_checks(inputs, bundle, modules, legacy, previous):
    exact(bundle,BUNDLE_KEYS,'auditor bundle')
    for value in bundle.values(): inputs.raw(value)
    post,peer,capture=modules['post'],modules['peer'],modules['capture']
    cp,cr,summary,capsule,observation,result,actual_peer,disposition=[inputs.doc(bundle[k]) for k in
        ('capture_plan','capture_plan_review','capture_summary','post_inputs','root_observation','validator_result','actual_peer','root_disposition')]
    capture['check_binding'](cp,cr,bundle['capture_plan'],fixed('capture'),fixed('capture_loader'))
    capture_clearance=inputs.doc(fixed('capture_root'))
    required_capture_sources={**capture_clearance['checked_files'],
        fixed('capture_root')['path']:fixed('capture_root')['sha256'],
        fixed('capture_peer')['path']:fixed('capture_peer')['sha256']}
    need(all(cp['input_refs'].get(p)==h for p,h in required_capture_sources.items()),
         'capture plan itself must include complete reviewed capture source/control closure')
    exact(summary,'schema status plan root_plan_review helper_source loader_source validator observation validator_result captured_file_count captured_total_bytes original_tool_terminal_collected original_parent_exit_reobserved compiler_launch_authorized proof_acceptance full_port_complete','capture summary')
    need(summary['schema']=='hol_completed_audit_post_capture_result_v1' and
         summary['status']=='finite_capture_and_pure_validation_passed_pending_actual_peer','capture summary status')
    for key,expected in [('plan',bundle['capture_plan']),('root_plan_review',bundle['capture_plan_review']),
         ('helper_source',fixed('capture')),('loader_source',fixed('capture_loader')),('validator',fixed('post')),
         ('observation',bundle['root_observation']),('validator_result',bundle['validator_result'])]:
        need(same(summary[key],expected),'capture summary link '+key)
    flags(summary,('original_tool_terminal_collected','original_parent_exit_reobserved','compiler_launch_authorized','proof_acceptance','full_port_complete'))
    expected_map={**cp['input_refs'],bundle['capture_plan']['path']:bundle['capture_plan']['sha256'],
                  bundle['capture_plan_review']['path']:bundle['capture_plan_review']['sha256']}
    need(same(observation['input_refs'],expected_map),'capture exact observed input map')
    captured={p:inputs.raw({'path':p,'sha256':h}) for p,h in expected_map.items()}
    need(nat(summary['captured_file_count'],'capture count')==len(captured) and
         nat(summary['captured_total_bytes'],'capture bytes')==sum(map(len,captured.values())),'capture complete counts')
    late=json.loads(json.dumps(cp['capsule'],allow_nan=False))
    need(late['refs']['root_evidence_observation'] is None,'capture pre-observation placeholder')
    late['refs']['root_evidence_observation']=bundle['root_observation']
    need(same(late,capsule),'only observation may be late-bound')
    out=cp['capture_directory']
    for key,name in [('post_inputs','post-inputs.json'),('root_observation','root-evidence-observation.json'),
                     ('validator_result','validator-result.json'),('capture_summary','capture-summary.json')]:
        need(bundle[key]['path']==out+'/'+name,'exact capture output leaf')
    captured[bundle['root_observation']['path']]=inputs.raw(bundle['root_observation'])
    # Full source-authenticated post validation, never merely shape/count checks.
    checked=post['validate'](capsule,captured)
    need(same(checked,result),'complete actual post-validator result differs')
    collection=inputs.doc(bundle['capture_collection'])
    argv=[PYTHON,'-I','-B','-c',inputs.raw(fixed('capture_loader')).decode('utf-8'),
          '--plan-sha256',bundle['capture_plan']['sha256'],'--review-sha256',bundle['capture_plan_review']['sha256']]
    peer['validate_capture_collection'](collection,argv,summary,post['validate_collection'])
    need(utc(observation['finished_utc'])<=utc(collection['recorded_utc']),'capture terminal chronology')
    refs=capsule['refs']
    need(same(refs['recipe'],fixed('audit_recipe')) and same(refs['guard'],fixed('audit_guard')),'exact completed-auditor V3')
    auditor_collection=inputs.doc(refs['tool_collection'])
    # Preserve the accepted model's ordinary collected new-auditor route.
    nat(auditor_collection['session_id'],'new audit session',True)
    need(auditor_collection['tool']=='write_stdin' and auditor_collection['session_id']!=42729,'new audit must be explicitly collected')
    expected_refs={'source_contract':fixed('post_contract'),'validator_source_review':fixed('post_root'),
       'capture_plan_review':bundle['capture_plan_review'],'capture_result':bundle['capture_summary'],
       'capture_tool_collection':bundle['capture_collection'],'auditor_tool_collection':refs['tool_collection'],
       'auditor_report':refs['auditor_report'],'validator_result':bundle['validator_result'],
       'root_evidence_observation':bundle['root_observation']}
    peer_pins=dict(expected_map)
    for value in [*expected_refs.values(),bundle['post_inputs']]:
        need(value['path'] not in peer_pins or peer_pins[value['path']]==value['sha256'],'conflicting expected peer pin')
        peer_pins[value['path']]=value['sha256'];inputs.raw(value)
    peer['validate_actual_peer'](actual_peer,expected_refs,peer_pins,collection['recorded_utc'])
    exact(disposition,DISPOSITION_KEYS,'root auditor disposition')
    need(disposition['schema']=='hol_remaining100_completed_audit_root_terminal_disposition_v1' and
         disposition['issuer']=='root' and disposition['status']=='read_only_completed_auditor_report_verified' and
         disposition['scope']=='completed_remaining100_auditor_collection_only_not_compiler_admission','root read-only disposition')
    links={'source_contract':fixed('post_contract'),'validator':fixed('post'),'validator_result':bundle['validator_result'],
       'root_evidence_observation':bundle['root_observation'],'independent_actual_review':bundle['actual_peer'],
       'tool_collection':refs['tool_collection'],'outer_outcome':refs['outer_outcome'],'concrete_bindings':refs['concrete'],
       'root_activation':refs['activation'],'linux_job_receipt':refs['linux_job_receipt'],'auditor_admission':refs['auditor_admission'],
       'auditor_report':refs['auditor_report'],'recovery_certificate':refs['recovery_certificate']}
    for key,value in links.items(): need(same(disposition[key],value),'root disposition link '+key)
    need(disposition['original_transport_gap_preserved'] is True and disposition['new_audit_tool_terminal_collected'] is True
         and nat(disposition['new_audit_tool_exit_code'],'new audit exit')==0,'root preserves transport gap and actual new zero')
    flags(disposition,('original_tool_terminal_collected','original_parent_exit_reobserved','compiler_launch_authorized','proof_acceptance','full_port_complete'))
    need(disposition['all_jobs_since_audit_listed'] is True and same(disposition['later_jobs'],[]),'initial route forbids disposition-time later jobs')
    guard=post['guard_functions'](inputs.raw(fixed('audit_guard')))
    recovery=inputs.doc(refs['recovery_certificate'])
    context=guard['validate_recovery'](inputs,recovery,inputs.doc(refs['producer_plan']),same,post['strict_json'])
    base=inputs.doc({'path':str(guard['BASE_GATE']),'sha256':guard['BASE_GATE_SHA']})
    baseline=inputs.doc(base['fresh_root_absence'])
    legacy['exact_leaders'](baseline['leaders'],previous['leaders'])
    need(len(previous['leaders'])==124,'replayed complete V6 historical baseline')
    leaders=list(context['leaders']);audit_receipt=inputs.doc(refs['linux_job_receipt'])
    legacy['validate_leader'](audit_receipt['leader']);leaders.append(audit_receipt['leader']);legacy['leader_union'](leaders)
    outcome=inputs.doc(refs['outer_outcome'])
    pids=sorted(set(previous['required_absent_pids'])|set(context['required_absent_pids'])|
                {nat(outcome['launcher_pid'],'audit launcher',True),nat(outcome['runner_pid'],'audit runner',True)})
    absence=inputs.doc(bundle['post_peer_absence'])
    full_absence=inputs.doc(disposition['post_terminal_absence'])
    exact(full_absence,'''started_utc finished_utc groups observations members errors disappeared schema leaders
        all_known_launcher_pids source root_finalizer_source admitted_recovery_context new_receipt new_launcher_start
        new_runner_start new_control_identities independent_actual_review proof_acceptance full_port_complete''',
        'complete source-bound post-peer absence')
    need(full_absence['schema']=='hol_remaining100_completed_audit_root_absence_v3','supported full guard absence schema')
    for key,value in [('source',fixed('audit_guard')),('root_finalizer_source',fixed('finalizer')),
        ('admitted_recovery_context',refs['auditor_admission']),('new_receipt',refs['linux_job_receipt']),
        ('new_launcher_start',refs['launch_start']),('new_runner_start',refs['runner_start']),
        ('independent_actual_review',bundle['actual_peer'])]:
        need(same(full_absence[key],value),'full guard absence provenance '+key);inputs.raw(value)
    launch,runner=inputs.doc(refs['launch_start']),inputs.doc(refs['runner_start'])
    need(same(full_absence['new_control_identities'],[launch['launcher_process_identity'],runner['runner_process_identity']]),
         'full guard absence exact authenticated new control identities')
    need(same(full_absence['all_known_launcher_pids'],pids),'full guard absence exact canonical controls')
    guard['validate_absence'](full_absence,leaders,pids,utc(actual_peer['recorded_utc']),utc(disposition['recorded_utc']),same)
    for key in ('started_utc','finished_utc','leaders','groups','observations','members','errors','disappeared'):
        need(same(absence[key],full_absence[key]),'V7 projection differs from full source-bound absence: '+key)
    need(same(absence['required_absent_pids'],full_absence['all_known_launcher_pids']), 'V7 projection control union differs')
    validate_absence(absence,leaders,pids,utc(actual_peer['recorded_utc']),utc(disposition['recorded_utc']),legacy,
                     'persistent_string_promotion_auditor_post_peer_absence_v7')
    receipt_paths={value['path'] for value in recovery['receipt_refs']}|{refs['linux_job_receipt']['path']}
    need(len(receipt_paths)==107,'recovered106 plus distinct audit receipt')
    for job in recovery['later_jobs']:
        receipt_paths.update(value['path'] for value in job['receipt_refs'])
    return {'leaders':leaders,'pids':pids,'after':utc(disposition['recorded_utc']),
            'sessions':{42729,2664,auditor_collection['session_id'],*[job['session_id'] for job in recovery['later_jobs']]},
            'receipt_paths':receipt_paths,'disposition':bundle['root_disposition'],'actual_peer':bundle['actual_peer']}


def validate_absence(value,leaders,pids,earliest,latest,legacy,schema):
    exact(value,'schema issuer started_utc finished_utc leaders groups required_absent_pids observations members errors disappeared proof_acceptance full_port_complete','complete fresh absence')
    need(value['schema']==schema and value['issuer']=='root','root absence schema')
    legacy['exact_leaders'](value['leaders'],leaders)
    need(same(value['required_absent_pids'],sorted(set(pids))) and
         same(value['groups'],sorted(row['pgrp'] for row in leaders)),'complete absence PID/group union')
    need(type(value['observations']) is list and bool(value['observations']),'nonempty absence observations')
    legacy['validate_absence'](value,leaders,len(value['observations']))
    need(all(row['pid'] not in pids for row in value['observations']),'known control PID remains')
    need(earliest<=utc(value['started_utc'])<=utc(value['finished_utc'])<=latest,'absence chronology')
    flags(value)


def later_control_pids(start,outcome,declared,earliest,ended,legacy):
    fields={'launcher_pid','runner_pid','producer_pid','worker_pid','child_pid','guard_pid','capture_pid'}
    identities={name[:-4]+'_identity':name for name in fields}
    vectors={'all_known_launcher_pids','all_known_control_pids','control_pids','launcher_pids'}
    need(type(declared) is list and bool(declared) and all(type(pid) is int and pid>0 for pid in declared)
         and len(declared)==len(set(declared)),'complete unique known control PIDs')
    need('launcher_pid' in start,'later start lacks launcher identity')
    for record in (start,outcome):
        for key,value in record.items():
            need(key not in ('pid','pids'),'unsupported unnamed control identity requires a reviewed successor')
            if key.endswith('_pids'):
                need(key in vectors,'unsupported explicit control PID vector requires a reviewed successor')
            if key.endswith('_pid'):
                need(key in fields,'unsupported explicit control PID field requires a reviewed successor')
                need(nat(value,'known '+key,True) in declared,'known control PID omitted: '+key)
            if key in vectors:
                need(type(value) is list and all(type(pid) is int and pid>0 and pid in declared for pid in value),
                     'known control PID vector omitted')
            if key in identities:
                need(type(value) is dict and 'pid' in value,'recorded control identity shape')
                need(nat(value['pid'],'control identity PID',True) in declared,'recorded control identity omitted')
                scalar=identities[key]
                if scalar in record: need(value['pid']==record[scalar],'control scalar/identity disagreement')
                need('start_ticks' in value or 'starttime' in value,'recorded control start identity required')
                for tick in ('start_ticks','starttime'):
                    if tick in value: nat(value[tick],'control start identity',True)
                if 'start_ticks' in value and 'starttime' in value: need(value['start_ticks']==value['starttime'],'control start fields disagree')
                if 'raw_stat' in value:
                    parsed=legacy['parse_proc_stat'](value['raw_stat'],value['pid'])
                    for name in ('pid','pgrp','ppid','start_ticks','state'):
                        if name in value: need(same(value[name],parsed[name]),'recorded/raw control identity disagreement')
                    if 'starttime' in value:
                        need(value['starttime']==parsed['start_ticks'],'recorded/raw control starttime disagreement')
            elif type(value) is dict and 'pid' in value:
                need(False,'unsupported named process identity requires a reviewed successor')
    for key in fields|set(identities):
        if key in start and key in outcome: need(same(start[key],outcome[key]),'start/outcome control identity disagreement')
    if 'recorded_utc' in start: need(earliest<=utc(start['recorded_utc'])<=ended,'later start observation chronology')
    for key in ('started_utc','finished_utc'):
        if key in start and key in outcome: need(utc(start[key])==utc(outcome[key]),'start/outcome timestamp disagreement')
    return declared


import ast
import copy
import math
import shlex

V10_FULL_COLLECTION_SCHEMA = 'promotion_generation4_preservation_actual_tool_terminal_collection_v1'
V10_FULL_OUTCOME_SCHEMA = 'promotion_generation4_preservation_outer_outcome_v1'
V10_TEMPLATE_SPECS = (
    (E+'/persistent-string-promotion-generation4-preservation-root-source-v2/command-template.json',
     'aaa1d46e24a8b9ee112bf2a58edc91d1b83d407136d3b04e31cf2466dd380eab'),
    (E+'/persistent-string-promotion-generation4-preservation-root-source-v3/command-template.json',
     '339b2864c00660091f5ec522157b3339ff09a50ee1df1d564a04d5629d371b38'),
)


def v10_full_collection_job(job):
    return job['collection_schema'] == V10_FULL_COLLECTION_SCHEMA


def v10_collection_key(value):
    value = ref(value)
    return ('exact_collection', value['path'], value['sha256'])


def v10_history_key(job):
    if job['session_id'] is None:
        need(v10_full_collection_job(job), 'null session requires exact full collection')
        return v10_collection_key(job['collection'])
    return nat(job['session_id'], 'observed actual session', True)


def v10_collection_validator(source, collection_schema, terminal_exit):
    """Only three AST predicates differ from pinned pure full11 validation.

    Raw collections are never normalized. Schema, terminal exit and stdout
    encoder are specialized; all shape/session/poll/metadata predicates remain.
    """
    need(type(source) is bytes and hashlib.sha256(source).hexdigest() == FIXED['post'][1], 'pinned pure collection validator bytes')
    need(collection_schema == V10_FULL_COLLECTION_SCHEMA, 'closed full collection schema')
    need(type(terminal_exit) is int and terminal_exit in (0, 1), 'actual terminal exit zero or one')
    parsed = ast.parse(source)
    selected_names = {'require', 'canon', 'same', 'strict_json', 'integer', 'utc', 'no_acceptance', 'validate_collection'}
    selected = [copy.deepcopy(node) for node in parsed.body if isinstance(node, ast.FunctionDef) and node.name in selected_names]
    need(len(selected) == len(selected_names) and {node.name for node in selected} == selected_names, 'exact pure validator function selection')
    function = next(node for node in selected if node.name == 'validate_collection')
    original = copy.deepcopy(function)
    schema_expr = ast.dump(ast.parse("collection['schema'] == 'hol_remaining100_completed_audit_actual_tool_terminal_collection_v1'", mode='eval').body, include_attributes=False)
    exit_expr = ast.dump(ast.parse("result['exit_code'] == 0", mode='eval').body, include_attributes=False)
    stdout_expr = ast.dump(ast.parse('canon(outcome)', mode='eval').body, include_attributes=False)
    replacements = {'schema': 0, 'exit': 0, 'stdout': 0}

    class Adapt(ast.NodeTransformer):
        def visit_Compare(self, node):
            shape = ast.dump(node, include_attributes=False)
            if shape == schema_expr:
                replacements['schema'] += 1
                return ast.copy_location(ast.parse("collection['schema'] == expected_collection_schema", mode='eval').body, node)
            if shape == exit_expr:
                replacements['exit'] += 1
                return ast.copy_location(ast.parse("result['exit_code'] == expected_terminal_exit", mode='eval').body, node)
            return self.generic_visit(node)

        def visit_Call(self, node):
            if ast.dump(node, include_attributes=False) == stdout_expr:
                replacements['stdout'] += 1
                return ast.copy_location(ast.parse('sorted_default_json(outcome)', mode='eval').body, node)
            return self.generic_visit(node)

    function = Adapt().visit(function)
    need(replacements == {'schema': 1, 'exit': 1, 'stdout': 1}, 'exact three bounded validator adaptations')
    need(ast.dump(original, include_attributes=False) != ast.dump(function, include_attributes=False), 'validator specialization required')
    selected = [function if node.name == 'validate_collection' else node for node in selected]
    module = ast.fix_missing_locations(ast.Module(body=selected, type_ignores=[]))
    namespace = {'datetime': datetime, 'hashlib': hashlib, 'json': json, 'math': math, 're': re, 'shlex': shlex,
                 'ROOT': ROOT, 'expected_collection_schema': collection_schema, 'expected_terminal_exit': terminal_exit,
                 'sorted_default_json': lambda value: json.dumps(value, sort_keys=True)}
    exec(compile(module, '<pinned-full11-validator-three-field-specialization>', 'exec', dont_inherit=True, optimize=0), namespace)
    return namespace['validate_collection']


def v10_historical_checked_map(inputs, pins, legacy, history):
    need(type(pins) is dict and bool(pins), 'finite historical checked map')
    for path, sha in pins.items():
        if path == ROOT+'/rocq/AguaLArenaPoolCopy0Loop.v' and sha == '5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f':
            provenance = legacy['v10_provenance'](inputs, history)
            retained = ref(provenance['before_source'])
            need(retained == {'path': E+'/pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v',
                              'sha256': sha}, 'exact historical Loop path and digest')
            inputs.raw(retained)
        elif path == V11_POOL_CHECKED_SOURCE and sha == V11_POOL_CHECKED_OLD:
            provenance = legacy['v11_pool_provenance'](inputs, history)
            retained = ref(provenance['before_source'])
            need(same(retained, {'path': V11_POOL_CHECKED_BEFORE, 'sha256': V11_POOL_CHECKED_OLD}),
                 'exact additional historical Pool path and digest')
            inputs.raw(retained)
        else:
            inputs.raw({'path': path, 'sha256': sha})


def v10_template_argv(inputs, specification, legacy, history):
    path, sha = specification
    template = inputs.doc({'path': path, 'sha256': sha})
    exact(template, 'schema actual_dispatch_performed_by_template actual_tool_collection_schema argv cwd full_port_complete outer_outcome_schema proof_acceptance stdout_encoding', 'reviewed preservation argv template')
    need(template['schema'] == 'promotion_generation4_preservation_root_command_template_v1' and
         template['actual_dispatch_performed_by_template'] is False and template['cwd'] == ROOT, 'inert independently derived command template')
    flags(template)
    need(template['actual_tool_collection_schema'] == V10_FULL_COLLECTION_SCHEMA and template['outer_outcome_schema'] == V10_FULL_OUTCOME_SCHEMA,
         'closed reviewed preservation schemas')
    need(template['stdout_encoding'] == "json.dumps(outcome,sort_keys=True)+'\\n' with default separators", 'reviewed root stdout format')
    argv = list(template['argv'])
    need(type(template['argv']) is list and len(argv) == 9 and all(type(value) is str for value in argv[:-1]), 'exact nine-token reviewed argv')
    need(argv[:4] == [PYTHON, '-I', '-B', '-c'], 'reviewed isolated loader prefix')
    deferred = argv[-1] is None
    if deferred:
        need(argv[7] == CLOUD+'/persistent-string-promotion-generation4-preservation-root-source-review-v2.json', 'sole deferred root-review path')
        need(inputs.pins.get(argv[7]) == '67d4c84b6e8ae3c197cf4621c175e8f3801aad53b257e1ba706e227d5de856f3', 'exact issued V2 root review required')
        argv[-1] = '67d4c84b6e8ae3c197cf4621c175e8f3801aad53b257e1ba706e227d5de856f3'
    root_ref = ref({'path': argv[7], 'sha256': argv[8]})
    review = inputs.doc(root_ref)
    need(review['issuer'] == 'root' and review['source_review_passed'] is True and review['actual_preservation_authorized_after_fresh_serial_admission'] is True,
         'preservation source root clearance')
    flags(review, ('compiler_launch_authorized', 'proof_acceptance', 'full_port_complete'))
    need(same(review['launcher'], {'path': argv[5], 'sha256': argv[6]}), 'reviewed source launcher identity')
    need(type(review['checked_files']) is dict and bool(review['checked_files']), 'preservation root finite source map')
    need(review['checked_files'].get(argv[5]) == argv[6], 'root source map binds matched launcher')
    if deferred:
        need(review['schema'] == 'persistent_string_promotion_generation4_preservation_root_source_review_v2', 'explicit V2 minimal-delta review schema')
        peer_ref = {'path': CLOUD+'/persistent-string-promotion-generation4-preservation-independent-source-review-v2.json', 'sha256': 'd1bb6aec8f0b56deb3b13ff6bc3fdcc125d768df2fd14453b6dc6c530f815b59'}
        need(same(review['independent_review'], peer_ref), 'V2 independent delta/conservation review')
        peer = inputs.doc(peer_ref)
        need(peer['schema'] == 'persistent_string_promotion_generation4_preservation_independent_source_review_v2' and
             peer['source_review_passed'] is True and same(peer['blocking_findings'], []) and
             same(peer['launcher'], review['launcher']) and same(peer['worker'], review['worker']), 'V2 independent source bindings')
        flags(peer, ('execution_authorization', 'compiler_launch_authorized', 'proof_acceptance', 'full_port_complete'))
        v10_historical_checked_map(inputs, peer['checked_files'], legacy, history)
        predecessor = inputs.doc({'path': CLOUD+'/persistent-string-promotion-generation4-preservation-root-source-review-v1.json',
                                  'sha256': 'd4b7c20165e6aacd349117b74aeb6b19c55865164c3dc8548e72d5c314682393'})
        need(predecessor['schema'] == 'persistent_string_promotion_generation4_preservation_root_source_review_v1' and
             predecessor['issuer'] == 'root' and predecessor['source_review_passed'] is True and
             predecessor['full_worker_and_launcher_source_reviewed'] is True, 'preserved V1 full review')
        flags(predecessor, ('compiler_launch_authorized', 'proof_acceptance', 'full_port_complete'))
        v10_historical_checked_map(inputs, predecessor['checked_files'], legacy, history)
        for template_path, template_sha in V10_TEMPLATE_SPECS:
            need(review['checked_files'].get(template_path) == template_sha, 'new root review must pin both independently derived argv templates')
    else:
        need(root_ref['sha256'] == 'd4b7c20165e6aacd349117b74aeb6b19c55865164c3dc8548e72d5c314682393' and
             review['schema'] == 'persistent_string_promotion_generation4_preservation_root_source_review_v1' and
             review['full_worker_and_launcher_source_reviewed'] is True, 'exact V1 full source review')
    v10_historical_checked_map(inputs, review['checked_files'], legacy, history)
    return argv


def v10_preservation_receipt(inputs, job, outcome, argv, legacy, history):
    generation = 'v2' if argv[8] == '67d4c84b6e8ae3c197cf4621c175e8f3801aad53b257e1ba706e227d5de856f3' else 'v1'
    source_root = E+'/persistent-string-promotion-generation4-preservation-source-'+generation
    outer_root = E+'/persistent-string-promotion-generation4-preservation-actual-'+generation
    review = inputs.doc({'path': argv[7], 'sha256': argv[8]})
    recipe_path = source_root+'/launch-recipe.json'
    recipe = inputs.doc({'path': recipe_path, 'sha256': review['checked_files'][recipe_path]})
    need(recipe['schema'] == 'persistent_string_promotion_generation4_preservation_source_recipe_v1', 'reviewed preservation recipe')
    flags(recipe, ('execution_authorization', 'compiler_launch_authorized', 'proof_acceptance', 'full_port_complete'))
    need(recipe['cwd'] == ROOT and same(recipe['python'], {'path': PYTHON, 'sha256': PYTHON_SHA}), 'reviewed preservation Python/cwd')
    need(same(recipe['worker'], review['worker']), 'reviewed worker binding')
    loader = inputs.raw(recipe['loader']).decode('utf-8')
    worker_argv = [PYTHON, '-I', '-B', '-c', loader, recipe['worker']['path'], recipe['worker']['sha256']]
    need(same(recipe['worker_command_argv'], worker_argv) and same(outcome['command_argv'], worker_argv), 'exact reviewed preservation worker argv')
    need(job['actual_command_count'] == 1 and len(job['receipt_refs']) == 1, 'one actual preservation command')
    attempt = outcome['attempt']
    evidence_root = '/workspace/.proof-native/persistent-string-promotion-generation4-preservation-jobs-'+generation
    need(type(attempt) is str and str(Path(attempt)) == attempt and str(Path(attempt).parent) == evidence_root and
         re.fullmatch(r'[0-9]{8}T[0-9]{6}-[0-9a-f]{32}', Path(attempt).name) is not None, 'exact reviewed command evidence root')
    receipt_ref = ref({'path': attempt+'/receipt.json', 'sha256': outcome['receipt_sha256']})
    need(same(job['receipt_refs'], [receipt_ref]), 'history receipt is the actual returned preservation receipt')
    receipt = inputs.doc(receipt_ref)
    need(same(receipt['command'], worker_argv) and receipt['cwd'] == ROOT and
         receipt['runner_sha256'] == recipe['runner']['sha256'] == legacy['RUNNER_SHA'] and
         same(receipt['executable'], recipe['python']), 'actual preservation command/runner/executable')
    need(receipt['status'] == outcome['runner_status'] and
         outcome['status'] == ('command_passed_not_proof_accepted' if job['exit_code'] == 0 else 'preservation_failed') and
         outcome['usable_as_origin'] is False, 'actual preservation outcome/status')
    need((job['exit_code'] == 0) == (receipt['status'] == 'command_passed_not_proof_accepted'), 'outer exit is the actual runner status projection')
    policy = {'lock': '/workspace/.proof-linux/proof.lock', 'reserve_bytes': 7*2**30, 'rss_cap_bytes': 2*2**30, 'sampling_seconds': 0.1, 'timeout_seconds': 600}
    need(same(recipe['policy'], policy), 'unchanged preservation resource/lock policy')
    receipt_policy = {k:v for k,v in policy.items() if k != 'lock'}
    receipt_policy.update(admission='headroom >= RSS cap + reserve', live='headroom >= reserve; summed process-group RSS <= cap',
                          warning='sampling is not an allocation reservation or hard cgroup limit')
    need(same(receipt['policy'], receipt_policy), 'actual preservation receipt policy')
    outputs = [E+'/persistent-string-promotion-failure-v4/'+name for name in ('inventory-before.json', 'inventory-after.json', 'whole-failed-generation.tar.gz', 'archive-manifest.json')]
    need(recipe['job_evidence_root'] == evidence_root and same(recipe['expected_output_paths'], outputs) and same(receipt['expected_outputs'], outputs), 'reviewed preservation evidence/output destinations')
    if job['exit_code'] == 0:
        need(type(receipt.get('outputs')) is dict and set(receipt['outputs']) == set(outputs), 'successful preservation has all four output digests')
        provenance = legacy['v10_provenance'](inputs, history)
        manifest_ref, archive_ref = ref(provenance['manifest']), ref(provenance['archive'])
        manifest = inputs.doc(manifest_ref)
        directory = Path(manifest_ref['path']).parent
        expected_output_hashes = {
            manifest_ref['path']: manifest_ref['sha256'], archive_ref['path']: archive_ref['sha256'],
            str(directory/'inventory-before.json'): manifest['inventory_before_sha256'],
            str(directory/'inventory-after.json'): manifest['inventory_after_sha256'],
        }
        need(same(receipt['outputs'], expected_output_hashes), 'successful outputs equal independently provenanced manifest/archive/inventories')
        for path, sha in expected_output_hashes.items():
            inputs.raw(ref({'path': path, 'sha256': sha}))
    need(job['launch_start']['path'] == outer_root+'/launch-start.json', 'reviewed preservation launch-start path')
    start = inputs.doc(job['launch_start'])
    need(start['root_review_sha256'] == argv[8], 'actual launch-start selects matched root review')
    need(type(receipt['inputs']) is dict and bool(receipt['inputs']), 'actual command finite input map')
    preflight_path = outer_root+'/preflight.json'
    preflight = inputs.doc({'path': preflight_path, 'sha256': receipt['inputs'][preflight_path]})
    flags(preflight)
    need(preflight['schema'] == 'promotion_generation4_preservation_preflight_v1' and preflight['root_serial_slot_assigned'] is True and
         same(preflight['command_argv'], worker_argv) and same(preflight['policy'], policy), 'actual source-bound preservation preflight')
    expected_inputs = {}
    def merge(mapping):
        need(type(mapping) is dict, 'finite preservation input component')
        for path, sha in mapping.items():
            need(path not in expected_inputs or expected_inputs[path] == sha, 'conflicting preservation input hashes')
            expected_inputs[path] = sha
    merge(preflight['checked_inputs']); merge(recipe['exact_input_sha256'])
    merge({argv[7]: argv[8], argv[5]: argv[6], job['launch_start']['path']: job['launch_start']['sha256']})
    for path in (preflight_path, outer_root+'/group-absence.json'):
        merge({path: receipt['inputs'][path]})
    need(same(receipt['inputs'], expected_inputs), 'complete actual preservation input union')
    v10_historical_checked_map(inputs, expected_inputs, legacy, history)


def v10_collected_pair(inputs, job, legacy, history):
    need(v10_full_collection_job(job) and job['role'] == 'whole_failed_generation_preservation', 'full11 route limited to preservation jobs')
    need(job['outcome_schema'] == V10_FULL_OUTCOME_SCHEMA, 'closed full11 outcome schema')
    code = nat(job['exit_code'], 'actual preservation exit')
    need(code in (0, 1), 'closed actual preservation exit')
    collection = inputs.doc(job['collection'])
    outcome = inputs.doc(job['outcome'])
    need(collection['schema'] == job['collection_schema'] and outcome['schema'] == job['outcome_schema'], 'full11 schema bindings')
    need(same(collection['session_id'], job['session_id']), 'actual full11 session binding')
    need(type(outcome['outer_exit_code']) is int and outcome['outer_exit_code'] == code, 'actual full11 outer exit binding')
    flags(collection); flags(outcome)
    validator = v10_collection_validator(inputs.raw(fixed('post')), job['collection_schema'], code)
    matches = []
    errors = []
    for specification in V10_TEMPLATE_SPECS:
        try:
            argv = v10_template_argv(inputs, specification, legacy, history)
            validator(collection, argv, outcome)
        except (ValueError, KeyError, TypeError) as error:
            errors.append(str(error))
        else:
            matches.append((specification, argv))
    need(len(matches) == 1, 'exactly one independently reviewed full11 dispatch must match: '+repr(errors))
    v10_preservation_receipt(inputs, job, outcome, matches[0][1], legacy, history)
    need(utc(outcome['finished_utc']) <= utc(collection['recorded_utc']), 'full11 collection predates terminal')
    return collection, outcome


def v10_null_preservers(inputs, record, sids, indexed, failed_job):
    """Resolve actual null sessions only through exact reviewed collections."""
    review = inputs.doc(record['independent_review'])
    exact(review, 'schema reviewer recorded_utc failed_collection whole_generation_manifest preservation_collections checked_files whole_generation_preserved originals_unchanged usable_as_origin blocking_findings proof_acceptance full_port_complete', 'independent preservation review')
    values = review['preservation_collections']
    need(type(values) is list and len(values) == len(sids), 'exact null-preserver collection vector')
    collections, keys = [], set()
    for sid, value in zip(sids, values):
        value = ref(value)
        candidates = [item for item in indexed.values() if same(item['job']['collection'], value)]
        need(len(candidates) == 1, 'null preserver must resolve to one listed exact collection')
        item = candidates[0]; pj = item['job']; key = v10_history_key(pj)
        need(same(pj['session_id'], sid), 'preserver exact observed session vector')
        need(key not in keys, 'duplicate null-preserver collection'); keys.add(key)
        if sid is None:
            need(v10_full_collection_job(pj), 'null preserver requires full11 actual collection')
        else:
            nat(sid, 'actual preservation session', True)
        need(pj['role'] == 'whole_failed_generation_preservation' and pj['exit_code'] == 0 and
             indexed[v10_history_key(failed_job)]['collected'] <= item['began'] <= item['collected'], 'successful later actual preservation job')
        collections.append(value)
    return collections, [indexed[key]['collected'] for key in keys]


def later_history(inputs, history_ref, context, legacy, parser):
    v11_history_require_activation()
    history=inputs.doc(history_ref)
    exact(history,'schema issuer recorded_utc root_disposition all_jobs_since_disposition_listed all_command_receipts_listed jobs all_known_control_pids proof_acceptance full_port_complete','post-disposition history')
    need(history['schema']=='persistent_string_promotion_post_disposition_history_v7' and history['issuer']=='root'
         and same(history['root_disposition'],context['disposition']),'post-disposition history authority')
    need(history['all_jobs_since_disposition_listed'] is True and history['all_command_receipts_listed'] is True,'complete later history assertions')
    flags(history);need(type(history['jobs']) is list,'explicit later job vector')
    leaders=list(context['leaders']);pids=set(context['pids']);sessions=set(context['sessions']);seen=set(context['receipt_paths'])
    last=context['after'];indexed={};failed=[];collection_keys=set()
    for job in history['jobs']:
        exact(job,'session_id role collection outcome launch_start collection_schema outcome_schema exit_code receipt_refs actual_command_count all_command_receipts_listed control_pids preservation','later ordinary job')
        if v10_full_collection_job(job):
            sid=job['session_id']
            if sid is not None:
                nat(sid,'later session',True);need(sid not in sessions,'duplicate or recovered later session');sessions.add(sid)
            job_key=v10_history_key(job)
            need(job_key not in indexed,'duplicate exact null-session collection')
        else:
            sid=nat(job['session_id'],'later session',True);need(sid not in sessions,'duplicate or recovered later session');sessions.add(sid)
            job_key=sid
        collection_key=v10_collection_key(job['collection'])
        need(collection_key not in collection_keys,'duplicate exact collected job');collection_keys.add(collection_key)
        need(job['role'] in ('ordinary_proof_or_audit','whole_failed_generation_preservation'),'later role')
        code=nat(job['exit_code'],'later exit');need(code in (0,1),'later exit outside closed route')
        if v11_generation5_job(job):
            collection,outcome=v11_generation5_collected_pair(inputs,job,legacy,history)
        elif v10_full_collection_job(job):
            collection,outcome=v10_collected_pair(inputs,job,legacy,history)
        else:
            collection,outcome=legacy['collected_pair'](inputs,job['collection']['path'],job['collection']['sha256'],
                 job['outcome']['path'],job['outcome']['sha256'],sid,code,job['collection_schema'],job['outcome_schema'])
        began,ended,collected=utc(outcome['started_utc']),utc(outcome['finished_utc']),utc(collection['recorded_utc'])
        earliest=last;need(last<=began<=ended<=collected,'post-disposition ordinary job order');last=collected
        need(job['all_command_receipts_listed'] is True and type(job['receipt_refs']) is list and
             nat(job['actual_command_count'],'later receipt count',True)==len(job['receipt_refs']),'no zero-command or incomplete later lane')
        start=inputs.doc(job['launch_start']);flags(start)
        control=later_control_pids(start,outcome,job['control_pids'],earliest,ended,legacy)
        if type(job['session_id'])is int and job['session_id']==73700:
            need(same(sorted(control),v11_failed_job_controls(inputs,job,legacy)),'complete exact failed V5 control union')
        pids.update(control)
        # A one-command job may name its single runner directly. For multiple
        # commands, do not infer that every receipt has the same runner parent.
        named_runners=set()
        if len(job['receipt_refs'])==1:
            for record in (start,outcome):
                if 'runner_pid' in record: named_runners.add(nat(record['runner_pid'],'single command runner',True))
                if 'runner_identity' in record: named_runners.add(nat(record['runner_identity']['pid'],'single command runner identity',True))
            need(len(named_runners)<=1,'one-command named runner identities disagree')
        receipts=[]
        for value in job['receipt_refs']:
            value=ref(value);need(value['path'] not in seen,'duplicate complete command receipt');seen.add(value['path'])
            receipt=inputs.doc(value);nat(receipt['schema'],'later runner schema');need(receipt['schema']==1,'later runner schema')
            rc=v11_receipt_exit(inputs,job,value,receipt)
            need(receipt['runner_sha256']==legacy['RUNNER_SHA'] and receipt['scope']=='command execution evidence only','later runner scope')
            need(receipt['status'] in ('command_passed_not_proof_accepted','command_failed','resource_stopped') and
                 ((rc==0)==(receipt['status']=='command_passed_not_proof_accepted')),'later terminal status/exit')
            need(began<=utc(receipt['started_utc'])<=utc(receipt['finished_utc'])<=ended,'later receipt chronology')
            flags(receipt);legacy['validate_leader'](receipt['leader'])
            parent=nat(receipt['leader']['ppid'],'recorded command runner parent',True)
            need(parent in control,'recorded command runner parent omitted from declared controls')
            need(not named_runners or parent in named_runners,'one-command receipt parent disagrees with named runner')
            leaders.append(receipt['leader']);receipts.append(receipt)
        need(code!=0 or all(r['exit_code']==0 for r in receipts),'successful later outcome contains failed command')
        if code: need(job['preservation'] is not None,'failed generation preservation required');failed.append(job)
        else: need(job['preservation'] is None,'successful job has failure disposition')
        indexed[job_key]={'job':job,'began':began,'collected':collected}
    legacy['leader_union'](leaders)
    for job in failed:
        record=inputs.doc(job['preservation'])
        exact(record,'schema issuer recorded_utc failed_session failed_collection whole_generation_manifest whole_generation_preserved originals_unchanged usable_as_origin preserved_by_sessions independent_review proof_acceptance full_port_complete','failed-generation disposition')
        if v10_full_collection_job(job) and job['session_id'] is None:
            need(record['schema']=='persistent_string_promotion_later_failure_preservation_v7' and record['issuer']=='root'
                 and record['failed_session'] is None and same(record['failed_collection'],job['collection']),'exact null failed generation identity')
        else:
            need(record['schema']=='persistent_string_promotion_later_failure_preservation_v7' and record['issuer']=='root'
                 and type(record['failed_session']) is int and record['failed_session']==job['session_id']
                 and same(record['failed_collection'],job['collection']),'failed generation identity')
        need(record['whole_generation_preserved'] is True and record['originals_unchanged'] is True and record['usable_as_origin'] is False,'whole failed generation unusable as origin')
        flags(record);inputs.raw(record['whole_generation_manifest'])
        sids=record['preserved_by_sessions']
        need(type(sids) is list and bool(sids),'preservation session vector')
        null_linkage=job['session_id'] is None or any(sid is None for sid in sids)
        if null_linkage:
            collections,preservation_times=v10_null_preservers(inputs,record,sids,indexed,job)
        else:
            need(type(sids) is list and bool(sids) and len(sids)==len(set(sids)),'preservation sessions')
            collections=[]
            for sid in sids:
                nat(sid,'preservation session',True);need(sid in indexed,'unlisted preservation session')
                item=indexed[sid];pj=item['job']
                need(pj['role']=='whole_failed_generation_preservation' and pj['exit_code']==0 and
                     indexed[job['session_id']]['collected']<=item['began']<=item['collected'],'successful later actual preservation job')
                collections.append(pj['collection'])
        review=inputs.doc(record['independent_review'])
        exact(review,'schema reviewer recorded_utc failed_collection whole_generation_manifest preservation_collections checked_files whole_generation_preserved originals_unchanged usable_as_origin blocking_findings proof_acceptance full_port_complete','independent preservation review')
        need(review['schema']=='persistent_string_promotion_later_failure_preservation_review_v7' and
             type(review['reviewer']) is str and review['reviewer'].strip() and review['reviewer']!='root','independent preservation reviewer')
        need(same(review['failed_collection'],job['collection']) and same(review['whole_generation_manifest'],record['whole_generation_manifest'])
             and same(review['preservation_collections'],collections) and same(review['blocking_findings'],[]),'preservation review bindings')
        need(review['whole_generation_preserved'] is True and review['originals_unchanged'] is True and review['usable_as_origin'] is False,'preservation review scope')
        flags(review);need(type(review['checked_files']) is dict and bool(review['checked_files']),'preservation finite checked map')
        for value in [job['collection'],record['whole_generation_manifest'],*collections]:
            need(review['checked_files'].get(value['path'])==value['sha256'],'preservation review omitted anchor')
        v10_historical_checked_map(inputs,review['checked_files'],legacy,history)
        if null_linkage:
            need(max(preservation_times)<=utc(review['recorded_utc'])<=utc(record['recorded_utc']),'preservation review chronology')
        else:
            need(max(indexed[sid]['collected'] for sid in sids)<=utc(review['recorded_utc'])<=utc(record['recorded_utc']),'preservation review chronology')
        last=max(last,utc(record['recorded_utc']))
    need(type(history['all_known_control_pids']) is list and same(history['all_known_control_pids'],sorted(pids)),'complete exact known control union')
    need(last<=utc(history['recorded_utc']),'history predates its records')
    return leaders,sorted(pids),max(last,utc(history['recorded_utc'])),sorted(sessions-context['sessions'])


def boundary_review(inputs, descriptor, gate, history_ref, baseline_ref, earliest):
    value=inputs.doc(descriptor);exact(value,BOUNDARY_KEYS,'independent final boundary')
    need(value['schema']=='persistent_string_promotion_v7_independent_final_boundary_review_v1' and
         value['scope']=='complete_post_disposition_serial_boundary_only_not_compiler_or_proof_acceptance','boundary schema/scope')
    need(type(value['reviewer']) is str and value['reviewer'].strip() and value['reviewer']!='root','distinct actual boundary reviewer')
    need(same(value['blocking_findings'],[]),'boundary blockers')
    for key in ('actual_boundary_review_passed','all_jobs_since_disposition_listed','all_command_receipts_listed',
                'complete_leader_and_control_union_verified','raw_absence_reparsed','failed_generations_preserved_and_unusable'):
        need(value[key] is True,'missing independently checked boundary fact '+key)
    flags(value,('compiler_launch_authorized','proof_acceptance','full_port_complete'))
    expected={'root_auditor_disposition':gate['auditor_bundle']['root_disposition'],'historical_baseline':baseline_ref,
              'post_disposition_history':history_ref,'final_root_absence':gate['fresh_root_absence']}
    for key,ref_value in expected.items(): need(same(value[key],ref_value),'boundary anchor '+key)
    pins={p:h for p,h in inputs.pins.items() if p!=descriptor['path']}
    need(same(value['checked_files'],pins),'exact independently derived complete boundary pin map')
    for ref_value in expected.values(): need(pins.get(ref_value['path'])==ref_value['sha256'],'boundary map omits anchor')
    need(earliest<=utc(value['recorded_utc'])<=utc(gate['issued_utc']),'boundary review chronology')


def validate(snapshot,bound,gate,gate_ref,v7plan,baseplan,previous,legacy,modules):
    v11_history_require_activation()
    exact(gate,GATE_KEYS,'root recovery one-shot gate')
    need(gate['schema']=='persistent_string_promotion_root_recovery_one_shot_schedule_v7' and gate['issuer']=='root','dedicated root recovery lane')
    for key in ('one_shot','serial_slot_assigned','all_intervening_jobs_listed','all_command_receipts_listed'):
        need(gate[key] is True,'root must explicitly attest and schedule '+key)
    flags(gate)
    for key,value in [('base_plan',v7plan['base_plan']),('recipe_sha256',baseplan['recipe']['sha256']),
                      ('expected_request_sha256',baseplan['expected_request_sha256']),('concrete_recipe',baseplan['concrete_recipe']),
                      ('command_argv',baseplan['command_argv']),('resource_contract',baseplan['resource_contract']),
                      ('destinations',v7plan['destinations'])]: need(same(gate[key],value),'unchanged V4 recipe/gate field '+key)
    inputs=Inputs(snapshot,bound,gate['input_refs'],modules['post']['strict_json'])
    need(gate_ref['path'] not in inputs.pins,'gate may not self-bind its own hash')
    inputs.all();source_reviews(inputs)
    context=bundle_checks(inputs,gate['auditor_bundle'],modules,legacy,previous)
    leaders,pids,last,sessions=later_history(inputs,gate['post_disposition_history'],context,legacy,modules['post']['strict_json'])
    absence=inputs.doc(gate['fresh_root_absence'])
    validate_absence(absence,leaders,pids,last,utc(gate['issued_utc']),legacy,'persistent_string_promotion_root_one_shot_absence_v7')
    baseline=baseplan['predecessors']['preservation2664']
    baseline_ref={'path':baseline['absence'],'sha256':baseline['pins'][baseline['absence']]}
    inputs.raw(baseline_ref)
    boundary_review(inputs,gate['independent_boundary_review'],gate,gate['post_disposition_history'],baseline_ref,utc(absence['finished_utc']))
    return {'gate':gate_ref,'issued_utc':gate['issued_utc'],'intervening_sessions':sessions,
            'leaders':leaders,'required_absent_pids':pids,'original_tool_terminal_collected':False,
            'original_parent_exit_reobserved':False,'auditor_root_disposition':context['disposition'],
            'root_assertion_scope':'Explicit complete finite serial history and one-shot root slot; no proof or reusable-origin acceptance.',
            'proof_acceptance':False,'full_port_complete':False}


"""HELD helper additions; one exact observed stopped-command exception."""
V11_HELPER_STATUS = 'SOURCE_CANDIDATE'
V11_HISTORY_STATIC_BINDINGS = {'canonical_promotion': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/pool-copy0-body-canonical-source-promotion-v1.json', 'sha256': '4dec58d18663ae9e7f4485ad97a2746c9f43208890b1a7e28147c0b953a88dcf'}, 'v5_root_preservation_disposition': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-generation5-failure-preservation-root-disposition-v1.json', 'sha256': '91fe0ac244407fd4b30335547efe76a3a179f20ec7f95d27897452856f1c6e79'}, 'v5_independent_preservation_review': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-generation5-preservation-independent-actual-review-v1.json', 'sha256': '87799efdce0474a05c12cb8cfd93121afd0ae080ea6138ba9aa5a4668418754b'}, 'v5_whole_generation_manifest': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-failure-v5/archive-manifest.json', 'sha256': '33df4970b386f0236ebac7612611694a805dfe5dbc03b9e0c887e5b3bdc2b2f9'}, 'v5_preservation_collection': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-generation5-preservation-actual-v1/tool-terminal-collection.json', 'sha256': 'b45a387a945edda08a5d3cff40dc075cb46be2dcd35d8c97eb844fa9080d7d1c'}, 'v5_root_actual_review': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-generation5-preservation-root-actual-review-v1.json', 'sha256': '18a9ef78f4c95c2309fe497183f7ad9913741c2ed3fa8c9ffe244917e9dc2996'}, 'v5_source_root_review': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-generation5-preservation-root-source-review-v1.json', 'sha256': '49302f723a68e89f03e2b109e1a2deafab8894fd9dbed9a5437adac1632fb5c5'}, 'v5_source_peer_review': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-generation5-preservation-independent-source-review-v1.json', 'sha256': 'd532badfee131b3280bd8dbdd79f2932f439c3c0ac375bb3b35bac9761e0b5ee'}}
V11_FAILURE_METADATA = {'path':CLOUD+'/persistent-string-promotion-v5-failure-root-metadata-disposition-v1.json',
 'sha256':'e4b5843198db776bafa6c439f156937501eca072faeebc172383422b20faf014'}
V11_FAILED_RECEIPT = {'path':'/workspace/.proof-native/linux-persistent-string-promotion-v5/evidence/20261211T004428-c1c4fa7826354c8c8b371eda175837ea/receipt.json',
 'sha256':'65d940393f00dbb895a6f6076244c504dde2bb930718155444ba872529e852ad'}
V11_FAILED_JOB_ANCHORS = {
 'collection':{'path':E+'/persistent-string-promotion-gate-materialization-root-launch-v5/guard-tool-terminal-collection.json','sha256':'f5cdf9d3b81aa72f68b78e6682891853b1f1da1c7aefe2bced6b80d5df7b6a80'},
 'outcome':{'path':E+'/persistent-string-promotion-actual-launch-v5/outer-outcome.json','sha256':'9a905ef159ee183e24f1b41e8c505c67e990df0356f966bd42a1eb2525e79649'},
 'launch_start':{'path':E+'/persistent-string-promotion-actual-launch-v5/launch-start.json','sha256':'1517435cad7d542319cee34767303e2f3a6480904483956d16c85874391951ad'},
}
V11_POOL_CHECKED_SOURCE = ROOT+'/rocq/AguaLArenaPoolCopy0.v'
V11_POOL_CHECKED_BEFORE = E+'/pool-copy0-body-reduction-repair-source-v1/before/AguaLArenaPoolCopy0.v'
V11_POOL_CHECKED_OLD = '31b28fa5d3ce18ed663188c376c601727b74afc568075b0997d8c0092a0dc280'

def v11_history_require_activation():
    need(V11_HELPER_STATUS=='SOURCE_CANDIDATE' and
         set(V11_HISTORY_STATIC_BINDINGS)=={'canonical_promotion','v5_root_preservation_disposition',
          'v5_independent_preservation_review','v5_whole_generation_manifest','v5_preservation_collection',
          'v5_root_actual_review','v5_source_root_review','v5_source_peer_review'} and
         all(value is not None for value in V11_HISTORY_STATIC_BINDINGS.values()),
         'HELD V11 helper: exact static preservation/promotion bindings unresolved')
    for value in V11_HISTORY_STATIC_BINDINGS.values():ref(value)

def v11_receipt_exit(inputs, job, receipt_ref, receipt):
    code=receipt['exit_code']
    if type(code) is int and code>=0:
        return nat(code,'later receipt exit')
    need(type(code) is int and code==-15,'only exact retained signal15 command exit is added')
    need(type(job['session_id']) is int and job['session_id']==73700 and
         job['role']=='ordinary_proof_or_audit' and type(job['exit_code']) is int and job['exit_code']==1 and
         type(job['actual_command_count']) is int and job['actual_command_count']==115 and
         job['all_command_receipts_listed'] is True,'exact failed V5 job for stopped receipt')
    need(same(ref(receipt_ref),V11_FAILED_RECEIPT),'exact retained failed receipt descriptor')
    metadata=inputs.doc(V11_FAILURE_METADATA)
    need(metadata['schema']=='persistent_string_promotion_v5_failure_root_metadata_disposition_v1' and
         metadata['issuer']=='root' and type(metadata['actual_tool_session']) is int and metadata['actual_tool_session']==73700 and
         metadata['actual_tool_terminal_collected'] is True and type(metadata['actual_tool_terminal_exit_code']) is int and
         metadata['actual_tool_terminal_exit_code']==1 and metadata['exact_reviewed_guard_dispatch_and_all_actual_returns_verified'] is True and
         type(metadata['command_receipt_count']) is int and metadata['command_receipt_count']==115 and
         same(metadata['failure_receipt'],V11_FAILED_RECEIPT),'exact pinned observed-failure disposition')
    for key in ('whole_failed_generation_archived','complete_control_union_accepted','fresh_current_absence_observed',
                'kernel_audit_performed','failed_generation_reusable_or_accepted','proof_acceptance','full_port_complete'):
        need(metadata[key] is False,'historical metadata cannot be upgraded '+key)
    checked=metadata['checked_files'];need(type(checked) is dict,'finite observed metadata map')
    for key,value in V11_FAILED_JOB_ANCHORS.items():
        need(same(job[key],value) and checked.get(value['path'])==value['sha256'],'exact observed failed-job '+key)
    prefix='/workspace/.proof-native/linux-persistent-string-promotion-v5/evidence/'
    expected={path:sha for path,sha in checked.items() if path.startswith(prefix) and path.endswith('/receipt.json')}
    need(len(expected)==115 and expected.get(V11_FAILED_RECEIPT['path'])==V11_FAILED_RECEIPT['sha256'],
         'complete pinned V5 command receipt census')
    need(type(job['receipt_refs']) is list and len(job['receipt_refs'])==115,'complete actual V5 receipt vector')
    actual={}
    for value in job['receipt_refs']:
        value=ref(value);need(value['path'] not in actual,'duplicate V5 receipt');actual[value['path']]=value['sha256']
    need(same(actual,expected),'V5 job selects exactly all115 retained actual receipts')
    stop=[{'pid':105627,'signal':15,'start_ticks':3927349}]
    need(receipt['status']=='resource_stopped' and receipt['failure']=='RuntimeError: wall time cap' and
         metadata['failure']==receipt['failure'] and metadata['failure_kind']=='supervised_compile_wall_time_cap_no_diagnostic_tactic_location' and
         metadata['failed_module']=='AguaLArenaPoolCopy0' and metadata['outer_status']=='producer_failed' and
         same(receipt['stop_action'],stop) and same(metadata['stop_action'],stop),'exact observed wall-cap stop')
    need(all(type(receipt['leader'][key]) is int and receipt['leader'][key]==value
             for key,value in {'pid':105627,'pgrp':105627,'ppid':105205,'start_ticks':3927349}.items()),'exact stopped leader identity')
    need(same(receipt['command'],['/workspace/.proof-native/opam/conleche-linux/bin/coqc','-q','-R','.','ConLeche','AguaLArenaPoolCopy0.v']) and
         receipt['cwd']=='/workspace/.proof-native/linux-persistent-string-promotion-v5','exact stopped command and cwd')
    policy={'admission':'headroom >= RSS cap + reserve','live':'headroom >= reserve; summed process-group RSS <= cap',
       'reserve_bytes':7*2**30,'rss_cap_bytes':4*2**30,'sampling_seconds':0.1,'timeout_seconds':300,
       'warning':'sampling is not an allocation reservation or hard cgroup limit'}
    need(same(receipt['policy'],policy),'unchanged actual compile resource policy')
    need(receipt['scope']=='command execution evidence only','stopped receipt scope')
    flags(receipt)
    # The exact receipt digest binds its executable identity. Runner identity,
    # collected output, receipt chronology, parent membership, leader union, and
    # terminal status equivalence retain their surrounding predicates. Never
    # normalize -15.
    return code





"""Exact retained controls for failed V5 session73700; no live observations."""
V11_FAILED_CONTROL_HISTORY = {
    'path': E+'/persistent-string-promotion-generation5-preservation-metadata-v1/history.json',
    'sha256': 'f1bf116668eb1c75d3dcc5bc1025a484e8eb024320a7d45ac801c487586b2113'}

def v11_failed_job_controls(inputs,job,legacy):
    need(type(job['session_id'])is int and job['session_id']==73700 and
         job['role']=='ordinary_proof_or_audit' and type(job['exit_code'])is int and job['exit_code']==1,
         'exact retained V5 job for control closure')
    for key,value in V11_FAILED_JOB_ANCHORS.items():
        need(same(job[key],value),'exact V5 control observation anchor '+key)
    history=inputs.doc(V11_FAILED_CONTROL_HISTORY)
    need(history['schema']=='persistent_string_promotion_generation5_preservation_history_v1' and
         type(history['actual_session'])is int and history['actual_session']==73700 and
         type(history['actual_exit_code'])is int and history['actual_exit_code']==1 and
         same(history['root_failure_metadata'],V11_FAILURE_METADATA) and
         same(history['actual_tool_collection'],V11_FAILED_JOB_ANCHORS['collection']),
         'exact retained V5 control metadata identity')
    flags(history,('fresh_current_absence_observed','compiler_launch_authorized','proof_acceptance','full_port_complete'))
    expected=[105111,105113,105114,105115,105205]
    need(same(history['new_controls'],expected) and same(job['control_pids'],expected),
         'all five observed V5 launcher ancestry and receipt-parent controls required')
    rows=history['observed_per_attempt_control_rows']
    need(type(rows)is list and [row['pid']for row in rows]==[105115,105114,105113,105111],
         'exact V5 raw observed launcher ancestry')
    excluded=history['excluded_persistent_executor']
    need(excluded['observed_parent_boundary']is True and type(excluded['pid'])is int and excluded['pid']==599,
         'only shared observed executor boundary excluded')
    preflight=inputs.doc(history['prior_preflight']);flags(preflight)
    need(preflight['schema']=='persistent_string_promotion_recovery_launch_preflight_v7',
         'retained V5 preflight schema')
    observed={row['pid']:row for row in preflight['prior_group_scan']['observations']}
    for index,row in enumerate(rows):
        parsed=legacy['parse_proc_stat'](row['raw_stat'],row['pid'])
        for key in ('pid','ppid','pgrp','start_ticks','state'):
            need(same(row[key],parsed[key]),'V5 retained raw ancestry identity '+key)
        need(row['ppid_from_raw_stat']==parsed['ppid'] and
             row['ppid']==(rows[index+1]['pid']if index+1<len(rows)else 599),
             'V5 observed ancestry linkage')
        need(row['pid']in observed and observed[row['pid']]['raw_stat']==row['raw_stat'],
             'V5 ancestry joined to original retained preflight scan')
    metadata=inputs.doc(V11_FAILURE_METADATA)
    need(same(metadata['observed_command_parent_pids'],[105205]) and
         len(history['new_leaders'])==115 and all(type(row['ppid'])is int and row['ppid']==105205 for row in history['new_leaders']),
         'producer control derives from all115 actual receipt parents')
    need(type(history['command_receipts'])is list and len(history['command_receipts'])==115 and
         all(type(value)is dict and set(value)=={'label','path','sha256'} and type(value['label'])is str for value in history['command_receipts']),
         'V5 labeled retained receipt descriptors')
    receipt_refs=[{key:value[key]for key in ('path','sha256')}for value in history['command_receipts']]
    need(same(receipt_refs,job['receipt_refs']) and
         type(job['actual_command_count'])is int and job['actual_command_count']==115 and job['all_command_receipts_listed']is True,
         'V5 complete retained receipt vector joined to control closure')
    start=inputs.doc(job['launch_start'])
    need(type(start['launcher_pid'])is int and start['launcher_pid']==rows[0]['pid'],
         'V5 observed launch-start launcher identity')
    return expected


"""Closed historical generation5 preservation route; source-only fragment.

This fragment performs no process scan, archive creation or proof execution.
Its caller supplies the complete finite physical input map and V11 provenance.
The exact64642 collection lacks local poll timestamps; no timestamps are added.
"""
V11_G5_COLLECTION_SCHEMA = 'promotion_generation5_preservation_actual_tool_terminal_collection_v1'
V11_G5_OUTCOME_SCHEMA = 'promotion_generation5_preservation_outer_outcome_v1'
V11_G5_SOURCE = E+'/persistent-string-promotion-generation5-preservation-source-v1'
V11_G5_OUTER = E+'/persistent-string-promotion-generation5-preservation-actual-v1'
V11_G5_EVIDENCE_ROOT = '/workspace/.proof-native/persistent-string-promotion-generation5-preservation-jobs-v1'
V11_G5_ATTEMPT = V11_G5_EVIDENCE_ROOT+'/20261211T011402-253e8f5a5d06410a97ae7e9c28e0dac9'
V11_G5_ANCHORS = {
 'template': {'path':E+'/persistent-string-promotion-generation5-preservation-root-source-v1/command-template.json','sha256':'543c9a437030a82c007e54e06e988daabde2d621a59e7d9ebd0507cf6a09e8c8'},
 'launcher': {'path':E+'/persistent-string-promotion-generation5-preservation-root-source-v1/launch.py','sha256':'aca32de3871608c89ec2b37d5e4040ac984abd77962f9cf27d98d315de99aacf'},
 'root_source': {'path':CLOUD+'/persistent-string-promotion-generation5-preservation-root-source-review-v1.json','sha256':'49302f723a68e89f03e2b109e1a2deafab8894fd9dbed9a5437adac1632fb5c5'},
 'source_peer': {'path':CLOUD+'/persistent-string-promotion-generation5-preservation-independent-source-review-v1.json','sha256':'d532badfee131b3280bd8dbdd79f2932f439c3c0ac375bb3b35bac9761e0b5ee'},
 'recipe': {'path':V11_G5_SOURCE+'/launch-recipe.json','sha256':'1b66732ff31c54b89db0771fa6dd4aea6ba9d9ea76633c77e2579aa5cc0769ee'},
 'worker': {'path':V11_G5_SOURCE+'/worker.py','sha256':'19e8e4ae57b7e973a2f38f4409fcae19938413f793669d0a50cb1d0a79df736a'},
 'loader': {'path':V11_G5_SOURCE+'/exact-source-dispatch-guard.py.txt','sha256':'3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694'},
 'collection': {'path':V11_G5_OUTER+'/tool-terminal-collection.json','sha256':'b45a387a945edda08a5d3cff40dc075cb46be2dcd35d8c97eb844fa9080d7d1c'},
 'outcome': {'path':V11_G5_OUTER+'/outer-outcome.json','sha256':'51b616b36de6f1ad9acdd3801208492eb8cf672474412204589f0001eb6f7ddf'},
 'launch_start': {'path':V11_G5_OUTER+'/launch-start.json','sha256':'dbf86de3c7bb9188f85f9c6dbedaf66d52f8cfc1c6d4cae5726de0f8370d4e4b'},
 'preflight': {'path':V11_G5_OUTER+'/preflight.json','sha256':'6488b9b37027251df5d86a1c8cf6844901f07d9c768994e21f187bfca8f6a729'},
 'receipt': {'path':V11_G5_ATTEMPT+'/receipt.json','sha256':'adfb505da98b033b9682793935c39529cce900745ca8e2061a88c5d796314455'},
 'manifest': {'path':E+'/persistent-string-promotion-failure-v5/archive-manifest.json','sha256':'33df4970b386f0236ebac7612611694a805dfe5dbc03b9e0c887e5b3bdc2b2f9'},
 'archive': {'path':E+'/persistent-string-promotion-failure-v5/whole-failed-generation.tar.gz','sha256':'6080e94cbed49f297ad236c1c3b8fe49aa0fcde57b237719e545982d04d9059c'},
 'root_actual': {'path':CLOUD+'/persistent-string-promotion-generation5-preservation-root-actual-review-v1.json','sha256':'18a9ef78f4c95c2309fe497183f7ad9913741c2ed3fa8c9ffe244917e9dc2996'},
 'timestamp_refusal': {'path':V11_G5_OUTER+'/confirm-attempt01-tool-return.json','sha256':'d11ca601069a0aded361dcf901be0569e743129d99874abcd54615426218e2c6'},
 'root_confirmation_source': {'path':V11_G5_OUTER+'/confirm-v2.py','sha256':'3e774e9f0ff03328cb37e0002292ea3b8f7f57bff968b44f1e6e32aba5937254'},
}


def v11_generation5_job(job):
    # Route every claim of this schema here, so a changed session cannot fall
    # through to a generic route. The exact64642 restriction is below.
    return job['collection_schema'] == V11_G5_COLLECTION_SCHEMA


def v11_generation5_collection_validator(source):
    """Pinned full11 validator with exact64642 untimed-wrapper specialization.

    Schema and stdout encoder differ. The exact four-statement poll timestamp
    block becomes its three-field wrapper predicate. Raw result shape, argv,
    session, ordered returns, top-last equality and successful terminal remain.
    """
    need(type(source) is bytes and hashlib.sha256(source).hexdigest() == FIXED['post'][1],
         'generation5 pinned pure collection validator')
    parsed = ast.parse(source)
    names = {'require','canon','same','strict_json','integer','utc','no_acceptance','validate_collection'}
    nodes = [copy.deepcopy(n) for n in parsed.body if isinstance(n,ast.FunctionDef) and n.name in names]
    need(len(nodes) == len(names) and {n.name for n in nodes} == names, 'generation5 exact pure function selection')
    function = next(n for n in nodes if n.name == 'validate_collection')
    shape = lambda n: ast.dump(n,include_attributes=False)
    schema_expr = shape(ast.parse("collection['schema'] == 'hol_remaining100_completed_audit_actual_tool_terminal_collection_v1'",mode='eval').body)
    stdout_expr = shape(ast.parse('canon(outcome)',mode='eval').body)
    old_poll = ast.parse("""require(set(call) == {'tool', 'arguments', 'tool_result', 'recorded_utc'}, 'poll fields')
instant = utc(call['recorded_utc'])
require(previous is None or previous <= instant, 'poll chronology')
previous = instant""").body
    new_poll = ast.parse("require(set(call) == {'tool', 'arguments', 'tool_result'}, 'exact untimed64642 poll fields')").body
    counts = {'schema':0,'stdout':0,'poll':0}
    class Adapt(ast.NodeTransformer):
        def visit_Compare(self,node):
            if shape(node) == schema_expr:
                counts['schema'] += 1
                return ast.copy_location(ast.parse('collection[\'schema\'] == expected_collection_schema',mode='eval').body,node)
            return self.generic_visit(node)
        def visit_Call(self,node):
            if shape(node) == stdout_expr:
                counts['stdout'] += 1
                return ast.copy_location(ast.parse('sorted_default_json(outcome)',mode='eval').body,node)
            return self.generic_visit(node)
        def visit_If(self,node):
            if isinstance(node.test,ast.Name) and node.test.id == 'index' and len(node.body)>=4 and all(shape(a)==shape(b)for a,b in zip(node.body[:4],old_poll)):
                counts['poll'] += 1
                node.body = copy.deepcopy(new_poll)+node.body[4:]
            return self.generic_visit(node)
    function=Adapt().visit(function)
    need(counts=={'schema':1,'stdout':1,'poll':1},'generation5 exact schema/stdout/untimed-wrapper delta')
    nodes=[function if n.name=='validate_collection' else n for n in nodes]
    module=ast.fix_missing_locations(ast.Module(body=nodes,type_ignores=[]))
    namespace={'datetime':datetime,'hashlib':hashlib,'json':json,'math':math,'re':re,'shlex':shlex,
               'ROOT':ROOT,'expected_collection_schema':V11_G5_COLLECTION_SCHEMA,
               'sorted_default_json':lambda value:json.dumps(value,sort_keys=True)}
    exec(compile(module,'<exact64642 untimed full11 specialization>','exec',dont_inherit=True,optimize=0),namespace)
    def validate(collection,argv,outcome):
        need(type(collection['session_id'])is int and collection['session_id']==64642,'only observed generation5 session64642')
        calls=[collection['start'],*collection['collections']]
        need([x['tool_result']['chunk_id']for x in calls]==['6f4053','6456f6','4282c6'],'all and only three observed generation5 returns')
        need(utc(outcome['started_utc'])<=utc(outcome['finished_utc'])<=utc(collection['recorded_utc']),
             'generation5 enclosing chronology; per-poll UTC is unavailable')
        return namespace['validate_collection'](collection,argv,outcome)
    return validate


def v11_generation5_template_argv(inputs,legacy,history):
    template=inputs.doc(V11_G5_ANCHORS['template'])
    exact(template,'schema actual_dispatch_performed_by_template actual_tool_collection_schema argv cwd full_port_complete outer_outcome_schema proof_acceptance stdout_encoding','generation5 exact reviewed command template')
    need(template['schema']=='promotion_generation5_preservation_root_command_template_v1' and
         template['actual_dispatch_performed_by_template']is False and template['cwd']==ROOT,'generation5 inert template')
    flags(template)
    need(template['actual_tool_collection_schema']==V11_G5_COLLECTION_SCHEMA and template['outer_outcome_schema']==V11_G5_OUTCOME_SCHEMA and
         template['stdout_encoding']=="json.dumps(outcome,sort_keys=True)+'\\n' with default separators",'generation5 closed schema/stdout')
    argv=template['argv']
    need(type(argv)is list and len(argv)==9 and all(type(x)is str for x in argv[:-1]) and argv[-1]is None,'generation5 exact deferred nine-token argv')
    loader=inputs.raw(V11_G5_ANCHORS['loader']).decode('utf-8')
    expected=[PYTHON,'-I','-B','-c',loader,V11_G5_ANCHORS['launcher']['path'],V11_G5_ANCHORS['launcher']['sha256'],V11_G5_ANCHORS['root_source']['path'],None]
    need(same(argv,expected),'generation5 sole reviewed loader/launcher/root selection')
    argv=list(argv);argv[-1]=V11_G5_ANCHORS['root_source']['sha256']
    review=inputs.doc(V11_G5_ANCHORS['root_source']);peer=inputs.doc(V11_G5_ANCHORS['source_peer'])
    need(review['schema']=='persistent_string_promotion_generation5_preservation_root_source_review_v1' and
         review['issuer']=='root' and review['source_review_passed']is True and
         review['actual_preservation_authorized_after_fresh_serial_admission']is True and
         same(review['independent_review'],V11_G5_ANCHORS['source_peer']),'generation5 root source clearance')
    flags(review,('compiler_launch_authorized','proof_acceptance','full_port_complete'))
    need(peer['schema']=='persistent_string_promotion_generation5_preservation_independent_source_review_v1' and
         peer['source_review_passed']is True and same(peer['blocking_findings'],[]) and
         same(peer['root_launcher'],V11_G5_ANCHORS['launcher']) and same(peer['root_launcher_command_template'],V11_G5_ANCHORS['template']),
         'generation5 independent exact launcher/template source review')
    flags(peer,('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'))
    need(same(review['launcher'],V11_G5_ANCHORS['launcher']) and same(review['worker'],V11_G5_ANCHORS['worker']) and
         same(peer['worker'],V11_G5_ANCHORS['worker']) and same(peer['recipe'],V11_G5_ANCHORS['recipe']),
         'generation5 reviewed worker/recipe bindings')
    for record in (review,peer):
        for name in ('launcher','template','recipe','worker'):
            value=V11_G5_ANCHORS[name]
            need(record['checked_files'].get(value['path'])==value['sha256'],'generation5 source map omitted '+name)
        v10_historical_checked_map(inputs,record['checked_files'],legacy,history)
    return argv


def v11_generation5_controls(job,preflight,receipt,root,legacy):
    """Retain every actually observed archive control, including ancestors."""
    need(same(job['control_pids'],[109912,109914,109915,109916]),'generation5 exact four observed controls')
    chain=preflight['launcher_observed_ancestry']
    need(type(chain)is list and len(chain)==5,'generation5 complete raw launcher ancestry')
    identities=[(109916,109915,109915,4104592,'R'),(109915,109915,109914,4104592,'S'),
                (109914,109914,109912,4104592,'S'),(109912,109912,599,4104590,'S'),(599,599,0,1908,'S')]
    for row,expected in zip(chain,identities):
        exact(row,'pid pgrp ppid start_ticks state raw_stat','generation5 raw ancestry row')
        need(all(type(row[key])is int and row[key]==value for key,value in zip(('pid','pgrp','ppid','start_ticks'),expected[:4])) and
             row['state']==expected[4],'generation5 exact ancestry identity')
        parsed=legacy['parse_proc_stat'](row['raw_stat'],row['pid'])
        need(all(same(parsed[key],row[key])for key in ('pid','pgrp','ppid','start_ticks','state')),
             'generation5 retained raw stat and structured identity agree')
    need(same(root['new_control_rows'],chain[:-1]),'generation5 root control rows match ancestry excluding only shared599')
    leader={'pid':109919,'pgrp':109919,'ppid':109916,'start_ticks':4104705,'rss_bytes':0,'state':'R'}
    need(same(receipt['leader'],leader) and same(root['new_worker_leader'],leader),'generation5 exact worker leader and launcher parent')


def v11_generation5_preservation_receipt(inputs,job,outcome,argv,legacy,history):
    recipe=inputs.doc(V11_G5_ANCHORS['recipe'])
    need(recipe['schema']=='persistent_string_promotion_generation5_preservation_source_recipe_v1' and recipe['cwd']==ROOT and
         same(recipe['python'],{'path':PYTHON,'sha256':PYTHON_SHA}) and same(recipe['worker'],V11_G5_ANCHORS['worker']) and
         same(recipe['loader'],V11_G5_ANCHORS['loader']),'generation5 closed recipe identity')
    flags(recipe,('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'))
    loader=inputs.raw(recipe['loader']).decode('utf-8')
    worker_argv=[PYTHON,'-I','-B','-c',loader,recipe['worker']['path'],recipe['worker']['sha256']]
    need(same(recipe['worker_command_argv'],worker_argv) and same(outcome['command_argv'],worker_argv),'generation5 exact worker argv')
    need(type(job['actual_command_count'])is int and job['actual_command_count']==1 and job['all_command_receipts_listed']is True and
         same(job['receipt_refs'],[V11_G5_ANCHORS['receipt']]),'generation5 exactly one observed preservation receipt')
    need(outcome['attempt']==V11_G5_ATTEMPT and outcome['receipt_sha256']==V11_G5_ANCHORS['receipt']['sha256'],'generation5 fixed actual attempt/receipt')
    receipt=inputs.doc(V11_G5_ANCHORS['receipt'])
    need(same(receipt['command'],worker_argv) and receipt['cwd']==ROOT and
         receipt['runner_sha256']==recipe['runner']['sha256']==legacy['RUNNER_SHA'] and
         same(receipt['executable'],recipe['python']),'generation5 actual command/runner/executable')
    need(type(receipt['exit_code'])is int and receipt['exit_code']==0 and receipt['failure']is None and
         receipt['status']==outcome['runner_status']==outcome['status']=='command_passed_not_proof_accepted' and
         outcome['usable_as_origin']is False,'generation5 exact successful preservation status')
    flags(receipt)
    policy={'lock':'/workspace/.proof-linux/proof.lock','reserve_bytes':7*2**30,'rss_cap_bytes':2*2**30,'sampling_seconds':0.1,'timeout_seconds':600}
    need(same(recipe['policy'],policy),'generation5 unchanged600s2GiB7GiB policy')
    receipt_policy={k:v for k,v in policy.items()if k!='lock'}
    receipt_policy.update(admission='headroom >= RSS cap + reserve',live='headroom >= reserve; summed process-group RSS <= cap',
                          warning='sampling is not an allocation reservation or hard cgroup limit')
    need(same(receipt['policy'],receipt_policy),'generation5 actual receipt policy')
    outputs=[E+'/persistent-string-promotion-failure-v5/'+name for name in ('inventory-before.json','inventory-after.json','whole-failed-generation.tar.gz','archive-manifest.json')]
    need(recipe['job_evidence_root']==V11_G5_EVIDENCE_ROOT and same(recipe['expected_output_paths'],outputs) and
         same(receipt['expected_outputs'],outputs),'generation5 exact evidence and four output destinations')
    provenance=legacy['v11_pool_provenance'](inputs,history)
    need(same(provenance['manifest'],V11_G5_ANCHORS['manifest']) and same(provenance['archive'],V11_G5_ANCHORS['archive']),
         'generation5 separate whole failed V5 provenance')
    manifest=inputs.doc(V11_G5_ANCHORS['manifest'])
    expected_outputs={outputs[0]:manifest['inventory_before_sha256'],outputs[1]:manifest['inventory_after_sha256'],
                      outputs[2]:V11_G5_ANCHORS['archive']['sha256'],outputs[3]:V11_G5_ANCHORS['manifest']['sha256']}
    need(same(receipt['outputs'],expected_outputs),'generation5 complete output hash join')
    for path,sha in expected_outputs.items():inputs.raw({'path':path,'sha256':sha})
    need(same(job['launch_start'],V11_G5_ANCHORS['launch_start']),'generation5 exact launch-start')
    start=inputs.doc(job['launch_start'])
    need(start['schema']=='promotion_generation5_preservation_start_v1' and start['root_review_sha256']==argv[8],
         'generation5 observed root source selection')
    preflight=inputs.doc(V11_G5_ANCHORS['preflight']);flags(preflight)
    need(preflight['schema']=='promotion_generation5_preservation_preflight_v1' and preflight['root_serial_slot_assigned']is True and
         same(preflight['command_argv'],worker_argv) and same(preflight['policy'],policy),'generation5 actual source-bound preflight')
    v11_generation5_controls(job,preflight,receipt,inputs.doc(V11_G5_ANCHORS['root_actual']),legacy)
    expected_inputs={}
    def merge(mapping):
        need(type(mapping)is dict,'generation5 finite input component')
        for path,sha in mapping.items():
            need(path not in expected_inputs or expected_inputs[path]==sha,'generation5 conflicting input hash')
            expected_inputs[path]=sha
    merge(preflight['checked_inputs']);merge(recipe['exact_input_sha256'])
    merge({argv[7]:argv[8],argv[5]:argv[6],job['launch_start']['path']:job['launch_start']['sha256']})
    for path in (V11_G5_ANCHORS['preflight']['path'],V11_G5_OUTER+'/group-absence.json'):merge({path:receipt['inputs'][path]})
    need(len(preflight['checked_inputs'])==2547 and len(recipe['exact_input_sha256'])==2482 and len(expected_inputs)==2550 and
         same(receipt['inputs'],expected_inputs),'generation5 exact complete2550 input union')
    v10_historical_checked_map(inputs,expected_inputs,legacy,history)


def v11_generation5_collected_pair(inputs,job,legacy,history):
    v11_history_require_activation()
    need(v11_generation5_job(job) and job['outcome_schema']==V11_G5_OUTCOME_SCHEMA and
         job['role']=='whole_failed_generation_preservation' and type(job['session_id'])is int and job['session_id']==64642 and
         type(job['exit_code'])is int and job['exit_code']==0 and job['preservation']is None,'only exact successful generation5 archive64642')
    for name in ('collection','outcome','launch_start'):
        need(same(job[name],V11_G5_ANCHORS[name]),'generation5 fixed observed '+name)
    collection=inputs.doc(job['collection']);outcome=inputs.doc(job['outcome'])
    exact(outcome,'schema started_utc finished_utc outer_exit_code status command_argv attempt receipt_sha256 runner_status proof_acceptance usable_as_origin full_port_complete','generation5 exact outer outcome')
    need(outcome['schema']==V11_G5_OUTCOME_SCHEMA and type(outcome['outer_exit_code'])is int and outcome['outer_exit_code']==0,
         'generation5 successful actual outer terminal')
    flags(collection);flags(outcome)
    argv=v11_generation5_template_argv(inputs,legacy,history)
    v11_generation5_collection_validator(inputs.raw(fixed('post')))(collection,argv,outcome)
    refusal=inputs.doc(V11_G5_ANCHORS['timestamp_refusal'])
    need(refusal['chunk_id']=='c840e4' and type(refusal['exit_code'])is int and refusal['exit_code']==1 and
         'ValueError: poll fields' in refusal['output'],'generation5 original timestamp-validator refusal retained')
    inputs.raw(V11_G5_ANCHORS['root_confirmation_source'])
    root=inputs.doc(V11_G5_ANCHORS['root_actual'])
    need(root['schema']=='promotion_generation5_preservation_root_actual_review_v1' and root['issuer']=='root' and
         root['actual_tool_session']==64642 and root['actual_terminal_chunk']=='4282c6' and root['actual_terminal_exit_code']==0 and
         root['full_actual_dispatch_start_all_polls_terminal_verified']is True and root['whole_failed_generation_preserved']is True and
         root['originals_unchanged_during_preservation']is True,'generation5 root actual preservation review')
    need(root['per_poll_local_recorded_utc_available']is False and root['per_poll_clock_chronology_claimed']is False and
         root['archive_digest_rechecked']is True and root['archive_independently_decoded_by_root']is False and
         root['failed_generation_usable_as_origin']is False and root['kernel_audit_performed']is False,
         'generation5 untimed-poll and archive review scope retained')
    flags(root)
    need(root['archive_manifest_sha256']==V11_G5_ANCHORS['manifest']['sha256'] and
         root['archive']['path']==V11_G5_ANCHORS['archive']['path'] and root['archive']['sha256']==V11_G5_ANCHORS['archive']['sha256'] and
         root['archive']['bytes']==44407803 and root['archive_member_count']==13289 and root['raw_resource_samples']==120 and
         root['actual_archive_runner_inputs_hashed']==2550,'generation5 exact reviewed preservation counts')
    v10_historical_checked_map(inputs,root['checked_files'],legacy,history)
    v11_generation5_preservation_receipt(inputs,job,outcome,argv,legacy,history)
    need(utc(outcome['finished_utc'])<=utc(collection['recorded_utc'])<=utc(root['recorded_utc']),'generation5 retained terminal/root chronology')
    return collection,outcome

