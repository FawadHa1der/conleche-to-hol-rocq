"""Seal finite independent source/fixture/control review, no production inputs."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib
import json

HERE=Path(__file__).resolve().parent
C=HERE.parents[1]
AUTHOR=HERE.parent/'hol-stage2-artifact-observer-cli-source-v1'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def ref(p):return {'path':str(p),'sha256':sha(p)}
def write(p,v):
    with p.open('x')as stream:json.dump(v,stream,sort_keys=True,indent=2);stream.write('\n')

assert sha(C/'hol_stage2_artifact_observer_cli_v1.py')=='59f45d85893f1a9ab38194224b92a840b089b331eefcd231954a16df6eeaeb8c'
assert sha(AUTHOR/'manifest-v1.json')=='6e22e9a21227bee54e3d0f92844196e5e7574422dbe01da3689fad9c40db7cec'
assert sha(AUTHOR/'freeze-v1.json')=='fe8af179a522d746e3de51cc0cce06304d3634dc1562194222c2efa5a9dae018'
manifest=json.loads((AUTHOR/'manifest-v1.json').read_text());checked=dict(manifest['checked_files'])
assert len(checked)==manifest['file_count']==72
for name,pin in checked.items():
    p=Path(name);assert p.is_file()and not p.is_symlink()and sha(p)==pin,name
assert sum(Path(name).stat().st_size for name in checked)==manifest['total_bytes']==637472
candidate=json.loads((C/'hol-stage2-artifact-observer-cli-source-candidate-v1.json').read_text())
for key in('source_candidate_ready','ready','activation_authorized','execution_authorized','proof_acceptance','full_port_complete'):assert candidate[key]is False
for key in('independent_review','actual_catalog','actual_command','actual_observation','actual_ordinary_job_receipt','actual_source_interpreter_origin','actual_tool_terminal'):assert candidate[key]is None
results=json.loads((HERE/'test-results-attempt01.json').read_text())
assert results['all_passed']is True
reproduced,independent=results['results']
assert reproduced['tests']==52 and independent['tests']==17
assert all(r['failures']==r['errors']==0 for r in results['results'])
author=json.loads((AUTHOR/'test-results-attempt02.json').read_text())
assert author['tests']==52 and author['inherited_tests_on_successor']==30 and author['new_tests']==22 and author['all_passed']is True
assert [s for s in author['output'].splitlines()if s.startswith('test_')]==[s for s in reproduced['output'].splitlines()if s.startswith('test_')]
prior=json.loads((AUTHOR/'initial-test-source-preservation-v1.json').read_text())
for name,pin in prior['files'].items():assert sha(AUTHOR/name)==pin
assert 'reconstructed' in prior['scope']and 'not claimed captured' in prior['scope']
extra=[AUTHOR/'manifest-v1.json',AUTHOR/'freeze-v1.json',HERE.parent/'hol-stage2-artifact-observer-cli-source-freeze-tool-collection-v1.json',
 HERE.parent/'hol-stage2-artifact-observer-independent-source-v2/test_independent_v2.py']
for path in list(HERE.iterdir())+extra:
    assert path.is_file()and not path.is_symlink();checked[str(path)]=sha(path)
report={'schema':'hol_stage2_artifact_observer_cli_independent_source_review_v1','recorded_utc':datetime.now(timezone.utc).isoformat(),
 'source':ref(C/'hol_stage2_artifact_observer_cli_v1.py'),'author_manifest':ref(AUTHOR/'manifest-v1.json'),'author_freeze':ref(AUTHOR/'freeze-v1.json'),
 'author_candidate':ref(C/'hol-stage2-artifact-observer-cli-source-candidate-v1.json'),'checked_files':checked,
 'disposition':'clear_source_only_pending_root_review','source_review_passed':True,'blocking_findings':[],
 'author_reproduced_tests':52,'independent_tests':17,'all_tests_passed':True,'author_named_cases_matched':True,
 'stdout_duration_byte_identity_claimed':False,'independent_test_failures':0,'tests':ref(HERE/'test-results-attempt01.json'),'narrative':ref(HERE/'REVIEW.md'),
 'core_v2_algorithms_constants_classes_unchanged':True,'six_argument_and_nine_field_contracts_unchanged':True,
 'actual_cli_or_production_entry':False,'actual_artifact_process_resource_map_lock_access':False,
 'actual_catalog':None,'actual_ordinary_job_receipt':None,'actual_tool_terminal':None,
 'source_candidate_ready':False,'ready':False,'root_source_clearance':False,'execution_authorized':False,'activation_authorized':False,
 'proof_acceptance':False,'full_port_complete':False}
rp=C/'hol-stage2-artifact-observer-cli-independent-source-review-v1.json';write(rp,report)
all_pins={**checked,str(rp):sha(rp)}
out={'schema':'hol_stage2_artifact_observer_cli_independent_source_manifest_v1','checked_files':all_pins,'file_count':len(all_pins),
 'total_bytes':sum(Path(p).stat().st_size for p in all_pins),'proof_acceptance':False,'full_port_complete':False}
write(HERE/'manifest-v1.json',out)
write(HERE/'freeze-v1.json',{'schema':'hol_stage2_artifact_observer_cli_independent_source_freeze_v1',
 'manifest':ref(HERE/'manifest-v1.json'),'review':ref(rp),'recorded_utc':datetime.now(timezone.utc).isoformat(),
 'source_review_passed':True,'execution_authorized':False,'activation_authorized':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'review':sha(rp),'manifest':sha(HERE/'manifest-v1.json'),'freeze':sha(HERE/'freeze-v1.json'),'checked_files':len(checked),
 'manifest_files':len(all_pins),'total_bytes':out['total_bytes'],'author_reproduced_tests':52,'independent_tests':17,'full_port_complete':False},sort_keys=True))
