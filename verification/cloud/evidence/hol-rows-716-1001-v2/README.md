# Decoder preparation with four outstanding histories

Use this [driver](../../hol_knot_decoder_schedule.py) and [monitor](../../hol_decoder_schedule_exit.py)
only after successful replay, reconstruction and independent review
of the [scheduled installer](../hol-rows-568-715-v3/README.md).
The driver and [independent reviewer](review.py) now pin the observed
result and review digests. The [reviewed predecessor](../hol-rows-568-715-v3/component-review.json)
adds 144 mathematical sources with no change to the theorem statements.

The [source](runner-static.json) and [independent](offline.json)
previews agree on [19 fields](compare.log), including the original
plan, observer and continuation. The [30 driver and regression tests](runner-tests.log)
and [16 independent tests](tests.log) passed. These are source and
fixture checks only.

The 286 original rows 716 through 1001 cover 776 exports and 98
declarations. If fully reviewed, they occupy initializer positions
712 through 997 in the [dependency order](../hol-semantic-order-v1/README.md).
Rows 603, 604, 606 and 612 remain outstanding through this segment.
After binding the two hashes, the [37 driver checks](bound-tests-root.log),
[16 independent checks](bound-review-tests.log) and
[19 successor checks](../hol-rows-1002-1128-v1/bound-decoder-tests.log)
passed. The [first test invocation](bound-tests.log) used a working
directory that duplicated the verification prefix. Use the checkout
root for driver tests. Both driver and independent source previews
for both scheduled segments reproduced their exact previous bytes.

`proof_acceptance=false`, `full_port_complete=false`.

## Linux launch

The [driver prefix](driver-prefix.gz) records 281 compilation commands,
the link and the linked unit inventory. All 283 commands reported
success. The [receipt chain](inspect-start.log) accounts for the 8,112
inputs in the [runtime request](request.gz), including 3,009 files
local to this build. The [admission](admission.gz) starts the separate
kernel replay. These launch records alone give no proof credit.
