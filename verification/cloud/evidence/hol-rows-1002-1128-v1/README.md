# Restore the four deferred history modules after row 1128

Run after the [scheduled decoder](../hol-rows-716-1001-v2/README.md)
has a verified result and component review. Bind those two digests to
RESULT1001 and REV1001 in the [driver](../../hol_knot_history_schedule.py)
and [reviewer](review.py). Keep them unset while the decoder is pending.

The [selection](runner-static.json) uses original rows 1002 through
1128 followed by 603, 604, 606 and 612. This places every definition
before the first quotation that needs it. The [independent preview](offline.json)
agrees on [all 20 common fields](compare.log). The 131 original
sources have 261 exports and 16 definitions, including two recursive
bodies. Completion would restore contiguous original coverage through
1128. This is a schedule only.

The [driver tests](runner-tests.log) passed 14 cases. The
[independent tests](runtime-tests.log) passed 19 cases including
a synthetic command and receipt inventory. No execution credit.
Reproduce from the checkout root with the pinned source inputs.

    python3 -B verification/cloud/test_hol_knot_history_schedule.py -v
    python3 -B verification/cloud/hol_knot_history_schedule.py
    cd verification/cloud/evidence/hol-rows-1002-1128-v1
    python3 -B review.py --offline
    python3 -B -m unittest -v test_runtime test_review

Use the [monitor](../../hol_history_schedule_exit.py) for the live
request. After execution require a successful reconstruction with
`--check` and independent `review.py --last 1128 --version 1`.

`proof_acceptance=false`, `full_port_complete=false`.
