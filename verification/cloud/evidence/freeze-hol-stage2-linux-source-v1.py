"""Freeze finite repository SOURCE candidate; no payload/provider/process reads."""
import ast
import hashlib
import json
from pathlib import Path
import stat

R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud'
D=C/'evidence/hol-dynamic-stage2-linux-source-v1'
S=C/'evidence/hol-dynamic-stage2-linux-source-design-v1'
READS={}
def read(path,expected=None):
    assert path.is_relative_to(R) and path.resolve()==path
    before=path.lstat();assert stat.S_ISREG(before.st_mode) and before.st_nlink==1
    identity=(before.st_dev,before.st_ino,before.st_mode,before.st_nlink,before.st_size,before.st_mtime_ns,before.st_ctime_ns)
    data=path.read_bytes();after=path.lstat()
    assert identity==(after.st_dev,after.st_ino,after.st_mode,after.st_nlink,after.st_size,after.st_mtime_ns,after.st_ctime_ns)
    value={'sha256':hashlib.sha256(data).hexdigest(),'bytes':len(data)}
    assert expected is None or value['sha256']==expected
    key=str(path.relative_to(R));assert key not in READS or READS[key]==value
    READS[key]=value;return data
def obj(path,expected=None):return json.loads(read(path,expected))
def emit(name,value):
    with (D/name).open('x')as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')

read(Path(__file__).absolute())
read(C/'HOL_DYNAMIC_STAGE2_LINUX_SOURCE_DESIGN_V1.md','00bf1ccf826d14bf2ebe12d3f76e78a9521a27a06db44bf37ff35b5b115fb7db')
obj(C/'hol-dynamic-stage2-linux-root-design-review-v1.json','b3aea321e3d7dad5c708eb66d55561c9c271509bae83522f1dc97799d9188d58')
obj(S/'exact-audit-contract.json','2d59cd998eb5f2449b3a5aded8e559fdf41d4bd478cfadccad82928102cae084')
inventory=obj(S/'inventory.json','2d702c62a256542c92e2f44ba98e1a659f4a8d7886579a234dd45f3a77f32b01')
for row in inventory['loads']:read(R/row['source'],row['sha256'])
accepted=obj(C/'hol-linux-math-prefix342-root-acceptance-v1.json','ff36862d820420ef2c448b325638b73f0e8d1809bb941b702ec783c7163f4f5b')
assert accepted['accepted_mathematical_source_prefix']==342 and accepted['stage2_acceptance']is False and accepted['full_port_complete']is False
obj(C/'hol-remaining100-completed-audit-root-terminal-disposition-v1.json','5cd10f63fb40f0706b552f8085a8d90f2c52b90a4cf52bbd5d4353c0a23742f9')
plan=obj(D/'source-plan-v1.json')
historical_build=obj(R/'verification/logs/hol-native-dynamic-restore-stage2-build-proposal-v8.json','d1fb1967e6d19749c74738793dea77b1c4ad35df0c1e6a64f0ec23ac04086497')
for old,row in zip(historical_build['new_sources'],[r for r in plan['load_rows']if r['preserved_source']is not None]):
    assert old['unit']==row['unit']
    command=old['command'];assert [command[i+1]for i,x in enumerate(command)if x=='-open']==row['opens']
    assert ('-pp'in command)==row['preprocess']
assert all(v is None for v in plan['anchors'].values())
assert plan['source_candidate_ready']is False and plan['execution_authorized']is False
for name,digest in plan['helpers'].items():read(C/name,digest)
for name in ('hol_stage2_linux_source_v1.py','hol_stage2_linux_audit_v1.py','HOL_DYNAMIC_STAGE2_LINUX_SOURCE_CANDIDATE_V1.md'):
    content=read(C/name)
    if name.endswith('.py'):ast.parse(content)
read(C/'evidence/make-hol-stage2-linux-controls-v1.py')
tests=obj(D/'pure-source-tests-v1.json');assert tests['case_count']==37 and tests['all_passed']is True
auditlog=read(D/'pure-audit-tests-v1.log').decode();assert 'Ran 23 tests' in auditlog and auditlog.endswith('\nOK\n')
for path in sorted(D.rglob('*')):
    if path.is_file():
        assert path.suffix in ('.py','.json','.in','.log')
        content=read(path)
        if path.suffix=='.py':ast.parse(content)
for path,row in list(READS.items()):read(R/path,row['sha256'])
emit('source-input-pins-v1.json',READS)
manifest={'schema':'hol_stage2_linux_source_candidate_v1','inputs':len(READS),
          'source_input_pins_sha256':hashlib.sha256((D/'source-input-pins-v1.json').read_bytes()).hexdigest(),
          'source_plan_sha256':READS[str((D/'source-plan-v1.json').relative_to(R))]['sha256'],
          'preserved_original_sources':33,'new_process_templates':3,'new_compiles_if_later_bound':36,
          'exact_dynamic_loads':35,'exact_exports':146,'declaration_pairs':37,'registration_witnesses':46,
          'pure_source_cases':37,'pure_audit_tests':23,'pure_protocol_mutation_subcases':1379,
          'accepted342_root_metadata_only':{'path':'verification/cloud/hol-linux-math-prefix342-root-acceptance-v1.json','sha256':'ff36862d820420ef2c448b325638b73f0e8d1809bb941b702ec783c7163f4f5b'},
          'actual_anchors':plan['anchors'],'source_candidate_ready':False,
          'runtime_supervisor_implemented':False,'runtime_supervisor_extension_design_requires_root_review':True,
          'raw_provider_metadata_extractor_and_authentication_implemented':False,
          'fullstate_line_decoder_and_runtime_receipt_binding_implemented':False,
          'new_compilation_or_kernel_execution':False,'execution_authorized':False,'proof_acceptance':False,'full_port_complete':False,
          'preserved_initial_drafts_and_test_failure':True,
          'scope':'source/templates/pure consistency predicates only; no operational launch or provider/lineage authentication'}
emit('manifest-v1.json',manifest)
print(json.dumps({'inputs':len(READS),'source_candidate_ready':False,'source_plan_sha256':manifest['source_plan_sha256']}))
