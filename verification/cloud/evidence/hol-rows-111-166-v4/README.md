# Prepare the equality and memo proofs for full HOL replay

The [previous run](../hol-rows-111-166-v3/README.md) stopped in row 134.
The [passing diagnostic](../hol-equality-focus-v1/review-eq-d.json)
covers 17 of the 23 exports in rows 134–137. The [staging tests](../../test_hol_equality_knot_tactics.py)
compare their bytes with the passing trial and the original row 137
source. The final memo wrapper at 136.5 and the dependent knot proofs
at 137.2–6 use new tactics. They require full replay. None of the
20 tactic changes modifies a theorem statement or declaration.
The last three edits use the end of the original quotation to identify
each of three identical tactics. Each replacement is reversed and the
entire source compared before replay.

All [34 tests](tests.log) passed. The observer checks cover all 23
exports and 13 declarations in the four edited units. The previous
three diagnostic reviews reproduced their stored output. The
registration boundary remains row 110. `full_port_complete=false`.

## Cached walks and fields

The next group contributes 75 tactic edits in 18 units between 138
and 156. Row 154 stays unchanged. The [40 tests](walk-tests.log)
check reversal and proof boundaries, including the earlier edits.
The new group covers 98 exports, 46 declarations and two types.
The separate row 147 lexer correction follows tactic staging.
Both focused review scripts reproduced their stored reports.

[Walk B](../hol-walk-focus-v1/README.md) checked 37 selected goals
in 20.386 seconds and [fields C](../hol-fields-focus-v1/README.md)
checked 14 in 28.373 seconds. These diagnostics share prerequisites
within each selection. Only the integrated run can establish that
the structural proofs and full dependency sequence also work.
