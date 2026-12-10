"""Rehash finite source/fixture/control files and seal independent review only."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib
import json

HERE=Path(__file__).resolve().parent
C=HERE.parents[1]
AUTHOR=HERE.parent/'hol-stage2-artifact-observer-source-v2'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def descriptor(p):return {'path':str(p),'sha256':sha(p)}
def write(p,v):
    with p.open('x')as stream:json.dump(v,stream,sort_keys=True,indent=2);stream.write('\n')

assert sha(C/'hol_stage2_artifact_observer_v2.py')=='bd9240c00b72f7be9227f7be047847bf71b51f2042fc26f436d2f07dbe6501b6'
assert sha(AUTHOR/'manifest-v2.json')=='cc68807286116a48f096950dd0224d13b44a38f853efa1e67cc47b3243b89b4f'
assert sha(AUTHOR/'freeze-v2.json')=='e918efda4f3d3abcea233d4288d2fe68a5b50a30f030d4802e49896d8f18a6cb'
manifest=json.loads((AUTHOR/'manifest-v2.json').read_text());checked=dict(manifest['checked_files'])
assert len(checked)==manifest['file_count']==34
for name,pin in checked.items():
    path=Path(name);assert path.is_file()and not path.is_symlink()and sha(path)==pin,name
assert sum(Path(name).stat().st_size for name in checked)==manifest['total_bytes']==322865
candidate=json.loads((C/'hol-stage2-artifact-observer-source-candidate-v2.json').read_text())
assert candidate['source_candidate_ready']is False and candidate['independent_review']is None
for key in('ready','execution_authorized','activation_authorized','proof_acceptance','full_port_complete'):assert candidate[key]is False
for key in('actual_catalog','actual_job_receipt','actual_native_interpreter_origin','actual_observation','actual_root_activation'):assert candidate[key]is None
results=json.loads((HERE/'test-results-attempt01.json').read_text())
assert results['all_passed']is True and results['author_reproduced_tests']==41 and results['independent_tests']==14
author=json.loads((AUTHOR/'own-test-results-attempt02.json').read_text())
for orig,reproduced in zip(author['suites'],results['results'][:4]):
    assert orig['source']==Path(reproduced['path']).name and orig['source_sha256']==reproduced['sha256']
    assert orig['tests']==reproduced['tests']and orig['failures']==reproduced['failures']==0 and orig['errors']==reproduced['errors']==0
    assert [s for s in orig['output'].splitlines()if s.startswith('test_')]==[s for s in reproduced['output'].splitlines()if s.startswith('test_')]
for path in list(HERE.iterdir())+[AUTHOR/'manifest-v2.json',AUTHOR/'freeze-v2.json',HERE.parent/'hol-stage2-artifact-observer-source-v2-freeze-tool-collection-v1.json']:
    assert path.is_file()and not path.is_symlink();checked[str(path)]=sha(path)
report={'schema':'hol_stage2_artifact_observer_independent_source_review_v2','recorded_utc':datetime.now(timezone.utc).isoformat(),
 'reviewed_source':descriptor(C/'hol_stage2_artifact_observer_v2.py'),'author_source_manifest':descriptor(AUTHOR/'manifest-v2.json'),
 'author_source_freeze':descriptor(AUTHOR/'freeze-v2.json'),'author_candidate':descriptor(C/'hol-stage2-artifact-observer-source-candidate-v2.json'),
 'disposition':'clear_source_only_pending_root_review','source_review_passed':True,'blocking_findings':[],
 'prior_blocker_families_corrected':3,'author_reproduced_tests':41,'independent_tests':14,'all_tests_passed':True,
 'author_named_cases_matched':True,'author_elapsed_stdout_byte_identity_claimed':False,'independent_run_failures':0,
 'checked_files':checked,'tests':descriptor(HERE/'test-results-attempt01.json'),'review_narrative':descriptor(HERE/'REVIEW.md'),
 'cli_or_production_entry_invoked':False,'actual_artifact_process_resource_map_lock_access':False,'actual_observer_anchor':None,'actual_terminal_anchor':None,
 'ready':False,'source_candidate_ready':False,'execution_authorized':False,'activation_authorized':False,'root_source_clearance':False,
 'proof_acceptance':False,'full_port_complete':False}
report_path=C/'hol-stage2-artifact-observer-independent-source-review-v2.json';write(report_path,report)
all_pins=dict(checked);all_pins[str(report_path)]=sha(report_path)
out={'schema':'hol_stage2_artifact_observer_independent_source_manifest_v2','checked_files':all_pins,'file_count':len(all_pins),
 'total_bytes':sum(Path(p).stat().st_size for p in all_pins),'proof_acceptance':False,'full_port_complete':False}
write(HERE/'manifest-v2.json',out)
freeze={'schema':'hol_stage2_artifact_observer_independent_source_freeze_v2','manifest':descriptor(HERE/'manifest-v2.json'),
 'review':descriptor(report_path),'recorded_utc':datetime.now(timezone.utc).isoformat(),'source_review_passed':True,
 'execution_authorized':False,'activation_authorized':False,'proof_acceptance':False,'full_port_complete':False}
write(HERE/'freeze-v2.json',freeze)
print(json.dumps({'review':sha(report_path),'manifest':sha(HERE/'manifest-v2.json'),'freeze':sha(HERE/'freeze-v2.json'),
 'checked_files':len(checked),'manifest_files':len(all_pins),'total_bytes':out['total_bytes'],'author_reproduced_tests':41,'independent_tests':14,'full_port_complete':False},sort_keys=True))
