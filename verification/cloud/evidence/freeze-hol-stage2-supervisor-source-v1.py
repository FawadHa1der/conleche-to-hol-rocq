"""Freeze additive finite source candidate. No operational module is imported."""
import ast
import hashlib
import json
from pathlib import Path
import stat

R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud'
D=C/'evidence/hol-dynamic-stage2-linux-supervisor-source-v1'
OLD=C/'evidence/hol-dynamic-stage2-linux-source-v1'
DESIGN=C/'evidence/hol-dynamic-stage2-linux-source-design-v1'
READS={}
REVIEWED={
 'hol_stage2_linux_supervisor_v1.py':'d4a5244ff1196fd1b5b44fc85bd76aea910023c8a5f754aaa17430d1c2c8507a',
 'hol_stage2_linux_runtime_contract_v1.py':'b1dfcb1ed454c135df6362851b354b48ef462a88f58214da18a86608ed526dc3',
 'hol_stage2_linux_runtime_v1.py':'9ebb79d1717f053584e1e4f4d38bb62dc7354457d01bb010ed5a6f438e883c07'}
def read(path,expected=None):
    assert path.is_relative_to(R)and path.resolve()==path
    before=path.lstat();assert stat.S_ISREG(before.st_mode)and before.st_nlink==1
    def ident(st):return(st.st_dev,st.st_ino,st.st_mode,st.st_nlink,st.st_size,st.st_mtime_ns,st.st_ctime_ns)
    content=path.read_bytes();assert ident(before)==ident(path.lstat())
    row={'sha256':hashlib.sha256(content).hexdigest(),'bytes':len(content)}
    assert expected is None or row['sha256']==expected
    key=str(path.relative_to(R));assert key not in READS or READS[key]==row
    READS[key]=row;return content
def obj(path,expected=None):return json.loads(read(path,expected))
def emit(name,value):
    with (D/name).open('x')as out:json.dump(value,out,indent=2,sort_keys=True);out.write('\n')

read(Path(__file__).absolute())
source=read(C/'hol_stage2_linux_source_v1.py','38ac8e3c8dee3bd6a4f440d831a9df2bdfd5ac8c626238fa5a54a1fec7192a5f')
tree=ast.parse(source)
assert all(isinstance(n,(ast.Import,ast.ImportFrom,ast.Assign,ast.Expr,ast.FunctionDef))for n in tree.body)
assert all(a.name in ('hashlib','json','math','re','shlex')for n in tree.body if isinstance(n,ast.Import)for a in n.names)
assert all(n.module=='pathlib'for n in tree.body if isinstance(n,ast.ImportFrom))
scope={};exec(compile(tree,'<pinned-pure-source-constructor>','exec'),scope)
inventory=read(DESIGN/'inventory.json',scope['INVENTORY_SHA'])
audit=read(DESIGN/'exact-audit-contract.json',scope['AUDIT_SHA'])
oldplan=obj(OLD/'source-plan-v1.json','a16f00dc4a2f27dc7809aebb18166c4813690e9060c7f8491f88f8fee2539af3')
obj(OLD/'manifest-v1.json','caf4eb3d92a8bb7aedf3fe7236fbe36446df39efcbf5ef7bd937aaa1bbff7954')
sources={row['source']:read(R/row['source'],row['sha256'])for row in json.loads(inventory)['loads']}
lineage=obj(D/'controls-v3/template-lineage-v1.json')
templates={row['unit']:read(R/row['source'],row['successor_template_sha256'])for row in lineage['templates']}
for row in lineage['templates']:
    name=row['unit'].lower()+'.ml.in'
    read(OLD/'controls-v2'/name,row['prior_template_sha256'])
plan=scope['source_plan'](inventory,audit,sources,templates)
for key in ('new_compiles','links','baseline_replays','dynamic_loads'):assert plan[key]==oldplan[key]
assert [r['unit']for r in plan['load_rows']]==[r['unit']for r in oldplan['load_rows']]
for before,after in zip(oldplan['load_rows'],plan['load_rows']):
    if before['preserved_source']is not None:assert before==after
for name,pin in REVIEWED.items():ast.parse(read(C/name,pin))
read(C/'hol_stage2_linux_audit_v1.py','05c869ef5b57381623cf9fcb722cfd121fe6a2b6364fffb14d46ece2f883efad')
for name,pin in scope['HELPERS'].items():read(C/name,pin)
read(C/'HOL_DYNAMIC_STAGE2_LINUX_SOURCE_CANDIDATE_V1.md','3aecde34ad9244c21a83f88ca6363eddb5c076affcb3c2f99468410980feccce')
read(C/'HOL_DYNAMIC_STAGE2_LINUX_SUPERVISOR_SOURCE_V1.md')
read(C/'evidence/make-hol-stage2-supervisor-controls-v1.py')
obj(C/'hol-linux-math-prefix342-root-acceptance-v1.json','ff36862d820420ef2c448b325638b73f0e8d1809bb941b702ec783c7163f4f5b')
own=obj(D/'pure-supervisor-tests-v3.json');assert own['tests']==20 and own['all_passed']is True
peer=obj(D/'independent-review/independent-source-review-final-v1.json','f04c63a1026e60cbf9a9109c7319d2e24376bbe0cf0577f1f72d489a4e0dafdb')
read(D/'independent-review/INDEPENDENT_SOURCE_REVIEW_FINAL_V1.md')
assert peer['tests_total']==62 and peer['test_errors']==peer['test_failures']==0
assert peer['blocking_findings_remaining_within_bounded_source_review']==[]
assert peer['activation_authorized']is False and peer['operational_adapter_imported']is False and peer['full_port_complete']is False
plan['schema']='hol_stage2_linux_supervisor_source_plan_v1'
plan['parent_source_plan_sha256']='a16f00dc4a2f27dc7809aebb18166c4813690e9060c7f8491f88f8fee2539af3'
plan['supervisor_source_pins']={str((C/name).relative_to(R)):pin for name,pin in REVIEWED.items()}
plan['supervisor_public_activation']='unconditionally_refused'
plan['actual_semantic_origin_provider_binding']=None
plan['actual_runtime_receipt_consumer']=None
plan['actual_outer_terminal_collection']=None
plan['control_successor_protocol']=['POSTAUDIT before terminal fork','nonce-bound terminal-fork ACK','held nested zombie status before nonce-bound reap ACK']
assert all(value is None for value in plan['anchors'].values())
assert plan['source_candidate_ready']is False and plan['execution_authorized']is False and plan['full_port_complete']is False
emit('source-plan-v1.json',plan)
for path in sorted(D.rglob('*')):
    if path.is_file():
        assert path.suffix in ('.py','.json','.in','.log','.md','.txt'),path
        content=read(path)
        if path.suffix=='.py':ast.parse(content)
for path,row in list(READS.items()):read(R/path,row['sha256'])
emit('source-input-pins-v1.json',READS)
manifest={'schema':'hol_stage2_linux_supervisor_source_candidate_v1','inputs':len(READS),
 'source_input_pins_sha256':hashlib.sha256((D/'source-input-pins-v1.json').read_bytes()).hexdigest(),
 'source_plan_sha256':hashlib.sha256((D/'source-plan-v1.json').read_bytes()).hexdigest(),
 'reviewed_supervisor_sources':REVIEWED,'preserved_original_sources':33,'additive_process_templates':3,
 'unchanged_eventual_new_compile_count':36,'unchanged_exact_dynamic_load_count':35,
 'own_pure_lifecycle_tests':20,'independent_source_regression_tests_reported':62,
 'independent_source_review_sha256':'f04c63a1026e60cbf9a9109c7319d2e24376bbe0cf0577f1f72d489a4e0dafdb',
 'independent_bounded_source_review_passed':True,'root_source_acceptance':None,
 'runtime_supervisor_source_implemented':True,'operational_adapter_imported_or_executed':False,
 'actual_process_or_resource_observation':False,'actual_compiler_or_kernel_execution':False,
 'semantic_origin_provider_binder_complete':False,'runtime_receipt_consumer_complete':False,
 'outer_terminal_collection_complete':False,'public_activation_refuses':True,
 'source_candidate_ready':False,'execution_authorized':False,'proof_acceptance':False,'full_port_complete':False,
 'actual_anchors':plan['anchors'],'all_drafts_and_failing_fixtures_preserved':True,
 'scope':'source and fictional regressions only; no actual runtime, provider or theorem acceptance'}
emit('manifest-v1.json',manifest)
print(json.dumps({'inputs':len(READS),'source_candidate_ready':False,'source_plan_sha256':manifest['source_plan_sha256']}))
