"""Exact proof-body edits for the staged HOL row 568 replay."""
import hashlib

from replay_hol_stage2 import require

UNIT = 'Source_fueled_run'
FILE = UNIT.lower() + '.ml'
ORIGINAL = 'df4b4ee197602b414e736aaeb400de4e681a57e99047f1b677a9f4f49486f3ea'
STAGED = '24a18914763baab9bb6846ab3d3150856d413f526ecbedb3f9fc3015a0fc031f'
EDITS = {
    'SOURCE_FUELED_RUN_NIL': (
        b'''  REWRITE_TAC[source_fueled_run_cases;distinctness "list"] THEN MESON_TAC[]''',
        b'''  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV[source_fueled_run_cases] THEN
  REWRITE_TAC[distinctness "list"] THEN MESON_TAC[]'''),
    'SOURCE_FUELED_RUN_CONS': (
        b'''  REWRITE_TAC[source_fueled_run_cases;distinctness "list";injectivity "list"] THEN MESON_TAC[]''',
        b'''  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV[source_fueled_run_cases] THEN
  REWRITE_TAC[distinctness "list";injectivity "list"] THEN MESON_TAC[]'''),
    'SOURCE_FUELED_FIXED_FOLD': (
        b'''  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CHECK_FULL_FOLD;SOURCE_BIND_SUCCESS;
    injectivity "sum";SOURCE_FUELED_RUN_NIL;SOURCE_FUELED_RUN_CONS] THEN MESON_TAC[]''',
        b'''  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_FULL_FOLD;injectivity "sum";SOURCE_FUELED_RUN_NIL] THEN MESON_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_FOLD;SOURCE_BIND_SUCCESS] THEN
    FIRST_X_ASSUM(fun ih ->
      DISCH_THEN(CHOOSE_THEN(fun h ->
        ACCEPT_TAC(MATCH_MP (CONJUNCT2 source_fueled_run_rules)
          (CONJ (CONJUNCT1 h) (MATCH_MP ih (CONJUNCT2 h)))))))]'''),
}


def repair(original):
    """Specialize cases only at the goal head, and use the fold IH explicitly."""
    require(hashlib.sha256(original).hexdigest() == ORIGINAL, 'wrong original row 568')
    data = original
    for name, (before, after) in EDITS.items():
        require(data.count(before) == 1 and not any(c in before + after for c in (b'`', b';;')),
                'unexpected proof span ' + name)
        data = data.replace(before, after)
    require(hashlib.sha256(data).hexdigest() == STAGED, 'wrong staged row 568')
    return data


def changes():
    return dict(source_changes=1, changed_module=UNIT, tactic_changes=list(EDITS),
                original_source_sha256=ORIGINAL, staged_source_sha256=STAGED)
