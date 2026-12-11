"""Freeze finite source/retained metadata only; never run collector or scan."""
import ast
import hashlib
import json
from pathlib import Path

R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-final-absence-source-v7';OLD=E/'persistent-string-promotion-final-absence-source-v6'
files={};sizes={}

def digest(raw):return hashlib.sha256(raw).hexdigest()
def encode(value):return (json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def read(path,sha=None):
    path=Path(path)
    assert path.is_relative_to(C)and path.suffix in ('.py','.json','.md','.diff','.txt')
    assert path.resolve(strict=True)==path and path.stat().st_size<=16*2**20
    raw=path.read_bytes();actual=digest(raw);assert sha is None or actual==sha,(str(path),sha,actual)
    assert str(path)not in files or files[str(path)]==actual
    files[str(path)]=actual;sizes[str(path)]=len(raw);return raw
def doc(path,sha=None):return json.loads(read(path,sha))
def ref(path):return {'path':str(path),'sha256':files[str(path)]}
def write(path,value):
    raw=encode(value)
    with path.open('xb')as stream:stream.write(raw)
    return {'path':str(path),'sha256':digest(raw)}

owned=['build-source.py','collector.py','collector-delta.diff','conservation.json','source-generation.json','command-template.json','root-disposition-template.json','terminal-collection-contract.json','build-tool-return.json','test-source.py','test-tool-return.json','CONTRACT.md','freeze-source.py']
for name in owned:read(H/name)
assert files[str(H/'collector.py')]=='4a0eac1e2c6fd5dac4d99bbe8aa7527a715613040bc60fc6a21f3d93485520c6'
generation=doc(H/'source-generation.json')
baseline=doc(OLD/'freeze.json','5729baf7237bd5752894f5e751c4ba22fd2291af87991c60bab12fe032ef0c30')
read(baseline['collector']['path'],baseline['collector']['sha256'])
read(baseline['manifest']['path'],baseline['manifest']['sha256'])
for name in ('command-template.json','root-disposition-template.json','terminal-collection-contract.json','build-source.py','test-source.py'):read(OLD/name)
for path,sha in generation['retained_history_source_pins'].items():read(path,sha)
source=read(H/'collector.py');ns={'C':C,'E':E}
names={'OUTER','OUTER_SHA','RECOVERY','RECOVERY_SHA','LEGACY','LEGACY_SHA','SOURCE_PINS'}
for node in ast.parse(source).body:
    if isinstance(node,ast.Assign)and len(node.targets)==1 and isinstance(node.targets[0],ast.Name)and node.targets[0].id in names:
        exec(compile(ast.Module(body=[node],type_ignores=[]),'<source-pin-literals-only>','exec'),ns)
for path,sha in ns['SOURCE_PINS'].items():read(path,sha)
terminal=doc(H/'terminal-collection-contract.json')
post=terminal['unchanged_post_validator'];read(post['path'],post['sha256'])
summary=E/'persistent-string-promotion-historical-representation-summary-source-v1'
read(summary/'summary_contract.py','016d30d8b3769ffb3e23ef0d97faa4b4f91880ac1a1aa70bbd5a6944fae68277')
read(summary/'API.md')
test_result=doc(H/'test-tool-return.json')
assert test_result['result']['chunk_id']=='f5f66d'and test_result['result']['exit_code']==0
assert 'Ran 18 tests' in test_result['result']['output']and test_result['result']['output'].endswith('OK\n')
test_names=[node.name for node in ast.walk(ast.parse(read(H/'test-source.py')))if isinstance(node,ast.FunctionDef)and node.name.startswith('test_')]
assert len(test_names)==18
checks={'schema':'persistent_string_promotion_final_absence_source_v7_author_checks_v1','source':ref(H/'collector.py'),'author_checks':18,'test_names':test_names,'observed_test_return':ref(H/'test-tool-return.json'),'conservation':ref(H/'conservation.json'),'actual_collector_or_scan_performed':False,'actual_preparation_performed':False,'source_review_passed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
write(H/'source-checks.json',checks);read(H/'source-checks.json')
manifest={'schema':'persistent_string_promotion_final_absence_source_v7_author_manifest_v1','author_task':'/root/hol_next_execution_review','collector':ref(H/'collector.py'),'baseline_freeze':ref(OLD/'freeze.json'),'source_generation':ref(H/'source-generation.json'),'source_checks':ref(H/'source-checks.json'),'files':dict(sorted(files.items())),'file_bytes':dict(sorted(sizes.items())),'checked_files_count':len(files),'source_metadata_bytes':sum(sizes.values()),'summary_contract_context':ref(summary/'summary_contract.py'),'summary_contract_imported_or_invoked':False,'historical_representation_scope':'Required opaque metadata bound by root-accepted full prepared-result SHA. No summary-derived authority or unauthenticated accounting census.','unchanged_interpreter_pin_rehashed':False,'scope':'Finite source and retained metadata only. No recursive traversal of proof/native inputs, archive contents or live process state. Existing baseline manifest is pinned context, not recursively expanded operational evidence.','root_source_review':{'path':str(C/'persistent-string-promotion-final-absence-root-source-review-v7.json'),'sha256':None},'source_review_passed':False,'actual_scan_or_activation':False,'actual_preparation_performed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
manifest_ref=write(H/'manifest.json',manifest)
freeze={'schema':'persistent_string_promotion_final_absence_source_v7_freeze_v1','collector':manifest['collector'],'manifest':manifest_ref,'author_checks':18,'observed_test_return':ref(H/'test-tool-return.json'),'checked_files_count':len(files),'source_metadata_bytes':sum(sizes.values()),'root_source_review':manifest['root_source_review'],'source_review_clearance_claimed':False,'actual_scan_or_activation':False,'actual_preparation_performed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
freeze_ref=write(H/'freeze.json',freeze)
print(json.dumps({'collector':manifest['collector'],'manifest':manifest_ref,'freeze':freeze_ref,'checked_files_count':len(files),'source_metadata_bytes':sum(sizes.values()),'author_checks':18,'actual_scan_or_activation':False,'full_port_complete':False},sort_keys=True))
