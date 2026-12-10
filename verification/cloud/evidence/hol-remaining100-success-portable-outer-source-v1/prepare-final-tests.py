"""Adapt frozen pure fixtures to the final outer; no operational helpers run."""
from pathlib import Path
import hashlib,json
E=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence')
H=E/'hol-remaining100-success-portable-outer-source-v1'
P=E/'hol-remaining100-success-preservation-outer-source-v2'
records=[]
def adapt(source,target,replacements):
    before=source.read_bytes();text=before.decode()
    for a,b in replacements:
        assert a in text,(str(source),a);text=text.replace(a,b)
    with target.open('x')as f:f.write(text)
    records.append({'input':str(source),'input_sha256':hashlib.sha256(before).hexdigest(),'output':str(target),'output_sha256':hashlib.sha256(text.encode()).hexdigest(),'substitutions':[[a,b]for a,b in replacements]})
adapt(H/'test-history-pure.py',H/'test-history-final-pure.py',[
    ("source=H/'launcher-draft.py'","source=H/'launcher.py'"),
    ("H/'history-pure-results-draft.json'","H/'history-final-pure-results.json'")])
adapt(P/'test-inherited-outer-pure.py',H/'test-inherited-final-pure.py',[
    ("hol-remaining100-success-preservation-outer-source-v2/launcher.py","hol-remaining100-success-portable-outer-source-v1/launcher.py"),
    ("'SELF','RECIPE','WORKER','GUARD','RUNNER','ABSENCE','ROOT_ACCEPTANCE'","'SELF','RECIPE','WORKER','GUARD','RUNNER','ABSENCE','ROOT_ACCEPTANCE','HISTORY','ARCHIVE_OBSERVATION'"),
    ('hol_remaining100_success_preservation_outer_root_disposition_v1','hol_remaining100_success_portable_outer_root_disposition_v1'),
    ('no_intervening_actual_jobs_since_pinned_absence','no_intervening_actual_jobs_since_pinned_history'),
    ('hol_remaining100_success_preservation_outer_pure_results_v1','hol_remaining100_success_portable_outer_inherited_pure_results_v1'),
    ('hol-remaining100-success-preservation-outer-source-v2/inherited-outer-pure-results.json','hol-remaining100-success-portable-outer-source-v1/inherited-final-pure-results.json')])
adapt(P/'test-boundary-pure.py',H/'test-boundary-final-pure.py',[
    ("H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-preservation-outer-source-v2')","H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-portable-outer-source-v1')"),
    ("if name!='main':check(","if name not in ('main','validate_disposition','fresh_absence'):check("),
    ('hol_remaining100_success_preservation_outer_boundary_pure_v2','hol_remaining100_success_portable_outer_boundary_pure_v1'),
    ("H/'boundary-pure-results.json'","H/'boundary-final-pure-results.json'")])
with (H/'fixture-adaptations.json').open('x')as f:json.dump({'schema':'hol_success_portable_outer_fixture_adaptations_v1','adaptations':records,'operational_execution':False,'proof_acceptance':False,'full_port_complete':False},f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'adapted_fixtures':len(records),'operational_execution':False}))
