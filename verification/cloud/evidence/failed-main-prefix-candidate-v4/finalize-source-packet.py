"""Freeze only after the source-only suites have collected successful terminals."""
from pathlib import Path
import hashlib,json,ast,shutil
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');E=C/'evidence/failed-main-prefix-candidate-v4'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
write=lambda p,j:p.write_text(json.dumps(j,indent=2,sort_keys=True)+'\n')
assert 'Ran 119 tests' in (E/'inherited-tests-attempt04.log').read_text() and (E/'inherited-tests-attempt04.log').read_text().rstrip().endswith('OK')
assert 'Ran 6 tests' in (E/'order-tests-attempt03.log').read_text() and (E/'order-tests-attempt03.log').read_text().rstrip().endswith('OK')
collection=read(E/'pure-suite-terminal-collections.json');assert collection['inherited']['tool_result']['exit_code']==0 and collection['inherited']['session_id']==31970
assert collection['ordering']['tool_result']['exit_code']==0 and collection['ordering']['session_id']==37505
old=read(E/'source-delta.json')['old_sources_unchanged']
for name,digest in old.items():assert sha(C/name)==digest,name
inputs=read(E/'actual-order-fixture-pins.json')['files']
for name,digest in inputs.items():assert Path(name).is_relative_to(C) and sha(Path(name))==digest,name
sources=['rocq_failed_main_prefix_common_v4.py','rocq_failed_main_prefix_v4.py','review_rocq_failed_main_prefix_v4.py']
tests=['failed_main_prefix_test_support_v4.py','test_rocq_failed_main_prefix_common_v4.py','test_rocq_failed_main_prefix_v4.py','test_rocq_failed_main_prefix_regressions_v4.py','test_rocq_failed_main_prefix_resources_v4.py','test_rocq_failed_main_prefix_archive_v4.py','test_rocq_failed_main_prefix_order_v4.py']
for name in sources+tests:ast.parse((C/name).read_text())
assert "COMMON_SHA = '"+sha(C/sources[0])+"'" in (C/sources[1]).read_text()
assert "COMMON_SHA = '"+sha(C/sources[0])+"'" in (C/sources[2]).read_text()
assert "PRODUCER_SHA = '"+sha(C/sources[1])+"'" in (C/sources[2]).read_text()
record=read(E/'test-invocation-record.json');record['inherited_attempts'][-1].update(terminal_exit_code=0,status='passed',tests_reported=119);write(E/'test-invocation-record.json',record)
summary={'schema':'failed_main_prefix_v4_pure_validation_v1','inherited_tests':119,'inherited_declared_method_definitions':96,'inherited_generated_methods':23,'additional_order_tests':6,'all_passed':True,'source_sha256':{name:sha(C/name) for name in sources},'test_sha256':{name:sha(C/name) for name in tests},'logs':{name:sha(E/name) for name in ['inherited-tests-attempt04.log','order-tests-attempt03.log']},'actual_retained_case':{'module_count':1713,'edge_count':19485,'valid_order_positions_differing':1320,'files':inputs},'old_files_unchanged':old,'actual_proof_execution':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False};write(E/'pure-validation.json',summary)
candidate={'schema':'failed_main_prefix_topological_order_candidate_v4','status':'source_only_frozen_pending_independent_and_root_review','scope':'Fresh V4 closed-prefix generation only; actual sort order recorded separately, historical plan/targets/commands unchanged.','source_sha256':summary['source_sha256'],'inherited_origin_schema':'rocq_failed_main_prefix_origin_v2','actual_failed_generation_session':53314,'actual_failed_generation_is_origin':False,'actual_failed_generation_resumable':False,'fresh_generation_required':True,'historical_plan_modified':False,'original_issuer_consumer_modified':False,'actual_new_sorted_order':None,'actual_build':None,'actual_result':None,'actual_kernel_receipt':None,'actual_preparation_authorization':False,'actual_execution_authorization':False,'resources_unchanged':{'coqdep_seconds':120,'coqdep_rss_bytes':1024**3,'kernel_seconds':3600,'kernel_rss_bytes':16*1024**3,'reserve_bytes':7*1024**3},'actual_fixture_modules':1713,'actual_fixture_edges':19485,'pure_validation':{'path':str(E/'pure-validation.json'),'sha256':sha(E/'pure-validation.json')},'source_delta':{'path':str(E/'source-delta.json'),'sha256':sha(E/'source-delta.json')},'scope_document':{'path':str(C/'FAILED_MAIN_PREFIX_V4_ORDER_SCOPE.md'),'sha256':sha(C/'FAILED_MAIN_PREFIX_V4_ORDER_SCOPE.md')},'actual_job_started':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
P=C/'failed-main-prefix-candidate-v4.json';assert not P.exists();write(P,candidate)
S=E/'source-snapshots';S.mkdir()
for name in sources+tests:shutil.copyfile(C/name,S/name)
freeze={'schema':'failed_main_prefix_v4_source_freeze_v1','candidate':{'path':str(P),'sha256':sha(P)},'sources':summary['source_sha256'],'tests':summary['test_sha256'],'old_controls':old,'retained_order_fixture_inputs':inputs,'pure_validation_sha256':sha(E/'pure-validation.json'),'actual_proof_execution':False,'execution_authorization':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False};write(E/'source-freeze.json',freeze)
files=[C/name for name in sources+tests]+[C/'FAILED_MAIN_PREFIX_V4_ORDER_SCOPE.md',P]+sorted(q for q in E.rglob('*') if q.is_file() and q.name!='manifest.json')
manifest={'schema':'failed_main_prefix_v4_source_manifest_v1','files':{str(p):{'sha256':sha(p),'bytes':p.stat().st_size} for p in files},'source_freeze_sha256':sha(E/'source-freeze.json'),'actual_proof_execution':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False};write(E/'manifest.json',manifest)
for p in files+[E/'manifest.json']:p.chmod(0o444)
print(json.dumps({'candidate':sha(P),'freeze':sha(E/'source-freeze.json'),'manifest':sha(E/'manifest.json'),'pure_validation':sha(E/'pure-validation.json'),'sources':summary['source_sha256']},indent=2))
