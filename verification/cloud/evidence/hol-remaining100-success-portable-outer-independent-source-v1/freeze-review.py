"""Freeze source-only independent review using explicit bounded source/metadata paths."""
import ast
import hashlib
import json
import stat
from pathlib import Path

R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'hol-remaining100-success-portable-outer-source-v1'
P=E/'hol-remaining100-success-portable-outer-independent-source-v1'
REPORT=C/'hol-remaining100-success-portable-outer-independent-source-review-v1.json'
CLARIFICATION=E/'hol-remaining100-success-portable-outer-source-clarification-v1.json'
CLARIFICATION_SHA='f9732da72594725a42d731fa1f7b151d52ab3151f2466dc33517191ff374758e'
SOURCE_SHA='dfd0c858460f8e733dcf13953a931dbe94e0fb1e6768116646aee34c11dce0f0'

def sha(b):return hashlib.sha256(b).hexdigest()
def read(p,d=None):
    p=Path(p);s=p.lstat()
    assert stat.S_ISREG(s.st_mode) and s.st_size<2*1024*1024
    assert p.is_absolute() and p.resolve(strict=True)==p
    b=p.read_bytes()
    if d is not None:assert sha(b)==d,(str(p),sha(b),d)
    return b
def ref(p):return {'path':str(p),'sha256':sha(read(p))}
def save(p,value):
    with p.open('x') as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')

verification=json.loads(read(P/'source-whitelist-verification.json'))
pins=verification['checked_files'];assert len(pins)==57
assert verification['author_whitelist_count']==53
assert verification['runtime_map_dereferences'] is False
assert pins[str(H/'manifest.json')]=='fa93a9abbc625280eee35fc3ea6378913bc9081c032a67d208f42efb5f31777b'
author_manifest=json.loads(read(H/'manifest.json',pins[str(H/'manifest.json')]))
assert len(author_manifest['checked_files'])==53
assert all(pins[p]==d for p,d in author_manifest['checked_files'].items())
for p,d in pins.items():read(p,d)
clarification=json.loads(read(CLARIFICATION,CLARIFICATION_SHA));pins[str(CLARIFICATION)]=CLARIFICATION_SHA
assert clarification['correct_disposition_field_count']==12
assert clarification['executable_change'] is clarification['frozen_core_modified'] is clarification['execution_authorization'] is False
template=json.loads(read(H/'root-disposition-template.json'))
assert len(template)==12 and set(template)==set(clarification['exact_disposition_fields'])
source=read(H/'launcher.py',SOURCE_SHA)
tree=ast.parse(source)
disposition=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='validate_disposition')
fields=ast.literal_eval(disposition.body[0].value).split()
assert len(fields)==12 and set(fields)==set(template)
for name in ('frozen_contract','frozen_outer','frozen_disposition_template'):
    desc=clarification[name];assert pins[desc['path']]==desc['sha256']
assert clarification['original_phrase'] in read(H/'CONTRACT.md').decode()

independent=json.loads(read(P/'independent-results.json'))
assert independent['counts']=={'positive':4,'refusal':47,'structural':28} and independent['total']==79
assert independent['source']=={'path':str(H/'launcher.py'),'sha256':SOURCE_SHA}
assert independent['actual_payload_or_archive_read'] is independent['actual_process_resource_lock_or_job'] is independent['main_executed'] is False
assert independent['fictional_roots_rebound_to_true_in_memory_hashes'] is True
for p,d in independent['checked_files'].items():assert pins[p]==d
ind_tool=json.loads(read(P/'independent-tool-collection.json'))
assert ind_tool['tool_result']['exit_code']==0 and ind_tool['tool_result']['chunk_id']=='515f75'
ind_terminal=json.loads(ind_tool['tool_result']['output']);assert ind_terminal['counts']==independent['counts']
assert ind_terminal['total']==79
reproduced={}
for name,count,counts in [
    ('history-final-pure-results.json',37,{'positive':1,'refusal':36}),
    ('inherited-final-pure-results.json',35,{'positive':3,'refusal':32}),
    ('boundary-final-pure-results.json',20,{'positive':4,'structural':16}),
]:
    b=read(P/name);assert b==read(H/name,pins[str(H/name)])
    value=json.loads(b);assert value['total']==count and value['counts']==counts
    assert value['proof_acceptance'] is value['full_port_complete'] is False
    reproduced[name]={'reference':ref(P/name),'cases':count,'counts':counts,'byte_identical_to_author_result':True}
repro=json.loads(read(P/'reproduction-tool-collection.json'))
assert len(repro['calls'])==4 and repro['author_source_cases_reproduced']==92
assert all(c['tool_result']['exit_code']==0 for c in repro['calls'])
assert [c['tool_result']['chunk_id'] for c in repro['calls']]==['60ccf6','b38987','de7f8e','3c3728']
assert [json.loads(c['tool_result']['output'])['total'] for c in repro['calls'][1:]]==[37,35,20]
adapt=json.loads(read(P/'reproduction-adaptations.json'))
assert adapt['source_logic_unchanged'] is True and len(adapt['adaptations'])==3
for item in adapt['adaptations']:
    before=read(item['source']['path'],item['source']['sha256']).decode()
    after=read(item['adapted']['path'],item['adapted']['sha256']).decode()
    old=item['only_replaced_expression'];new=item['replacement_expression']
    assert before.count(old)==1 and before.replace(old,new)==after
    assert Path(item['result_path']).parent==P

own_names=['check-independent.py','independent-results.json','independent-tool-collection.json',
    'prepare-reproduction.py','reproduction-adaptations.json','source-whitelist-verification.json',
    'test-history-final-pure.py','test-inherited-final-pure.py','test-boundary-final-pure.py',
    'history-final-pure-results.json','inherited-final-pure-results.json','boundary-final-pure-results.json',
    'reproduction-tool-collection.json','REVIEW.md','freeze-review.py']
own_pins={str(P/n):sha(read(P/n)) for n in own_names}
checked_files={**pins,**own_pins}
report={
    'schema':'hol_remaining100_success_portable_outer_independent_source_review_v1',
    'reviewer':'hol_outer_peer','review_scope':'independent source, fictional fixtures and finite authorized metadata only',
    'source_review_passed':True,'blocking_findings':[],
    'proof_acceptance':False,'full_port_complete':False,'execution_authorization':False,
    'compiler_launch_authorized':False,'actual_decoder_launch_authorized':False,
    'source':ref(H/'launcher.py'),
    'source_candidate':ref(C/'hol-remaining100-success-portable-outer-source-candidate-v1.json'),
    'source_manifest':ref(H/'manifest.json'),'source_freeze':ref(H/'freeze.json'),
    'source_freeze_collection':ref(E/'hol-remaining100-success-portable-outer-source-freeze-collection-v1.json'),
    'contract':ref(H/'CONTRACT.md'),'documentation_clarification':ref(CLARIFICATION),
    'worker_independent_source_review':ref(C/'hol-remaining100-success-portable-independent-source-review-v2.json'),
    'worker_root_source_review':ref(C/'hol-remaining100-success-portable-root-source-review-v2.json'),
    'worker':ref(E/'hol-remaining100-success-portable-source-v2/worker.py'),
    'pure_recipe_factory':ref(E/'hol-remaining100-success-portable-source-v2/make-recipe.py'),
    'binding':ref(E/'hol-remaining100-success-portable-binding-v1/root-bindings.json'),
    'concrete_recipe':ref(E/'hol-remaining100-success-portable-binding-v1/root-concrete-recipe.json'),
    'historical_history':ref(E/'hol-remaining100-success-portable-binding-v1/historical-history.json'),
    'materialization_observation':ref(E/'hol-remaining100-success-portable-binding-v1/root-materialization-observation.json'),
    'checked_files':checked_files,'review_notes':ref(P/'REVIEW.md'),
    'independent_checks':{'result':ref(P/'independent-results.json'),'tool_collection':ref(P/'independent-tool-collection.json'),
        'cases':79,'counts':independent['counts'],'fictional_roots_rebound_to_true_in_memory_hashes':True},
    'author_reproduction':{'cases':92,'results':reproduced,'tool_collection':ref(P/'reproduction-tool-collection.json'),
        'adaptations':ref(P/'reproduction-adaptations.json'),'output_destinations_only_changed':True},
    'all_test_attempts_retained':True,'failed_test_attempts':0,
    'closed_disposition_field_count':12,'binding_field_count':17,'historical_field_count':14,
    'exact_input_count':20,'exact_output_count':5,'part_byte_lengths':[50331648,50331648,49558822],
    'historical_leader_count':235,'historical_control_count':18,'historical_live_absence_claimed':False,
    'source_failure_boundary_preserved':True,'receipt_parent_coverage_preserved':True,
    'exact_checked_buffer_dispatch_preserved':True,'complete_future_scan_required':True,
    'resource_policy':{'outer_headroom_bytes':9*2**30,'outer_free_disk_bytes':4*2**30,
        'runner_rss_bytes':2*2**30,'runner_reserve_bytes':7*2**30,'timeout_seconds':600,'sample_seconds':0.1},
    'history_validator_scope':'fixed root observation, retained final terminal, control-relevant raw aliases, parent relation and exact historical union; no generic closed identity/session or complete start/poll replay claim',
    'separate_worker_validator_scope':'reviewed decoder V2 supplies closed identity/session and complete retained tool collection validation',
    'actual_job_history_review_performed_here':False,'actual_process_or_resource_scan_performed':False,
    'archive_or_original_payload_read':False,'operational_main_executed':False,
    'compiler_proof_toolchain_lock_or_git_operation':False,'runtime_map_dereferenced':False,
    'remaining_root_requirements':['complete actual historical metadata provenance review',
        'no intervening actual jobs since pinned historical record',
        'fresh one-shot serial disposition after source review',
        'actual strict complete scan and resource admission',
        'complete request/start/every-poll/final collection',
        'actual receipt/resource/every-output and ordered reconstruction review',
        'independent actual output review before later scheduling'],
    'original42729_terminal_gap_repaired':False,'original42729_parent_exit_gap_repaired':False,
    'accepted_mathematical_prefix_changed':False,
}
save(REPORT,report)
manifest_pins={**checked_files,str(REPORT):sha(read(REPORT))}
for p,d in manifest_pins.items():read(p,d)
manifest={'schema':'hol_remaining100_success_portable_outer_independent_source_manifest_v1',
    'checked_files':manifest_pins,'file_count':len(manifest_pins),
    'read_scope':'explicit source/metadata whitelist plus own source-only review packet; no runtime map traversal',
    'independent_source_cases':79,'author_source_cases_reproduced':92,
    'source_review_passed':True,'blocking_findings':[],'execution_authorization':False,
    'proof_acceptance':False,'full_port_complete':False}
save(P/'manifest.json',manifest)
freeze={'schema':'hol_remaining100_success_portable_outer_independent_source_freeze_v1',
    'source':ref(H/'launcher.py'),'report':ref(REPORT),'manifest':ref(P/'manifest.json'),
    'documentation_clarification':ref(CLARIFICATION),'independent_source_cases':79,'author_source_cases_reproduced':92,
    'source_review_passed':True,'blocking_findings':[],'actual_operational_execution':False,
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(P/'freeze.json',freeze)
for p,d in manifest_pins.items():read(p,d)
assert json.loads(read(REPORT))['source_review_passed'] is True
print(json.dumps({'report':ref(REPORT),'manifest':ref(P/'manifest.json'),'freeze':ref(P/'freeze.json'),
    'checked_file_count':len(manifest_pins),'independent_source_cases':79,'author_source_cases_reproduced':92,
    'source_review_passed':True,'blocking_findings':[],'actual_operational_execution':False,
    'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
