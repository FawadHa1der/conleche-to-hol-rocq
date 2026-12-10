"""Source-only draft assembler. Pending concrete pins deliberately cannot authorize execution."""
import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'hol-remaining100-success-portable-outer-source-v1'
prior=E/'hol-remaining100-success-preservation-outer-source-v2/launcher.py'
raw=prior.read_bytes();assert hashlib.sha256(raw).hexdigest()=='d855a64849aa0e4280fecb3ebdb19d8458505ec44909d82154b9881e42c69949'
source=raw.decode()
replacements=[
 ('Source-only outer collection for exact successful producer/auditor byte preservation.', 'Source-only outer collection for independent archive decoding and portable split.'),
 ("HERE = E / 'hol-remaining100-success-preservation-source-v1'", "HERE = E / 'hol-remaining100-success-portable-source-v2'"),
 ("SELF = E / 'hol-remaining100-success-preservation-outer-source-v2/launcher.py'", "SELF = E / 'hol-remaining100-success-portable-outer-source-v1/launcher.py'"),
 ("OUT = E / 'hol-remaining100-success-preservation-outer-v1'", "OUT = E / 'hol-remaining100-success-portable-outer-v1'"),
 ("REVIEW = C / 'hol-remaining100-success-preservation-outer-root-disposition-v2.json'", "REVIEW = C / 'hol-remaining100-success-portable-outer-root-disposition-v1.json'"),
 ("RECIPE = HERE / 'launch-recipe.json'", "RECIPE = E / 'hol-remaining100-success-portable-binding-v1/root-concrete-recipe.json'"),
 ("RECIPE_SHA = '4f54118ba48fe0bc6d0b4a87a45b2472a4890736b498babc7087bc1e99b0d1dc'", "RECIPE_SHA = None  # root concrete source binding pending"),
 ("WORKER_SHA = '6af183d052e5f2f3b8261652e70835b51eaa22b6b7c548a437885e7bfa7dd6a3'", "WORKER_SHA = '7168d6004360732d37a0f91d2bc3fab5d7e97e53816bb30b88aef0118d5ecab2'"),
 ('no_intervening_actual_jobs_since_pinned_absence','no_intervening_actual_jobs_since_pinned_history'),
 ('hol_remaining100_success_preservation_outer_root_disposition_v1','hol_remaining100_success_portable_outer_root_disposition_v1'),
 ('hol_remaining100_success_preservation_fresh_absence_v1','hol_remaining100_success_portable_fresh_absence_v1'),
 ('hol_remaining100_success_preservation_outer_launch_start_v1','hol_remaining100_success_portable_outer_launch_start_v1'),
 ('hol_remaining100_success_preservation_runner_start_v1','hol_remaining100_success_portable_runner_start_v1'),
 ('hol_remaining100_success_preservation_outer_outcome_v1','hol_remaining100_success_portable_outer_outcome_v1'),
 ("str(ROOT_ACCEPTANCE):ROOT_ACCEPTANCE_SHA}", "str(ROOT_ACCEPTANCE):ROOT_ACCEPTANCE_SHA,str(HISTORY):HISTORY_SHA,\n            str(ARCHIVE_OBSERVATION):ARCHIVE_OBSERVATION_SHA}"),
 ("prior = h['strict_json'](checked(ABSENCE, ABSENCE_SHA)); leaders, pids = validate_retained_absence(prior, h)",
  "history = h['strict_json'](checked(HISTORY, HISTORY_SHA)); leaders, pids = validate_history(history, h)"),
 ("len(recipe['exact_input_sha256']) == 1524", "len(recipe['exact_input_sha256']) == EXPECTED_INPUT_COUNT"),
 ("byte preservation and full readback; no compiler or mathematical acceptance", "independent byte-level archive decoding and portable split; no compiler or mathematical acceptance")]
for old,new in replacements:assert old in source,old;source=source.replace(old,new)
constants="""
HISTORY = E / 'hol-remaining100-success-portable-binding-v1/historical-history.json'
HISTORY_SHA = None  # root concrete historical metadata binding pending
EXPECTED_INPUT_COUNT = None  # exact concrete recipe census pending
ARCHIVE_OBSERVATION = E / 'hol-remaining100-success-preservation-root-launch-v1/root-evidence-observation.json'
ARCHIVE_OBSERVATION_SHA = 'd17be4d59ae88488fadf51bd6865ce332081f605a54c3785e600f81f6865de19'
ARCHIVE_OUTER = E / 'hol-remaining100-success-preservation-outer-source-v2/launcher.py'
ARCHIVE_OUTER_SHA = 'd855a64849aa0e4280fecb3ebdb19d8458505ec44909d82154b9881e42c69949'
ARCHIVE_RECIPE = E / 'hol-remaining100-success-preservation-source-v1/launch-recipe.json'
ARCHIVE_RECIPE_SHA = '4f54118ba48fe0bc6d0b4a87a45b2472a4890736b498babc7087bc1e99b0d1dc'

"""
source=source.replace('\ndef require(value, message):',constants+'\ndef require(value, message):')
source=source.replace('\ndef fresh_absence(leaders, pids, h):','\n'+(H/'history-functions.py.txt').read_text()+'\n\ndef fresh_absence(leaders, pids, h):')
ast.parse(source)
with (H/'launcher-draft-v2.py').open('x') as f:f.write(source)
print(json.dumps({'draft_sha256':hashlib.sha256(source.encode()).hexdigest(),'actual_anchors_complete':False,'execution_authorization':False}))
