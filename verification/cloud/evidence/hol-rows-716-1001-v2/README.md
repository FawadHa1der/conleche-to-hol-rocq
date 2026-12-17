# Decoder preparation with four outstanding histories

Use this [driver](../../hol_knot_decoder_schedule.py) and [monitor](../../hol_decoder_schedule_exit.py)
only after successful replay, reconstruction and independent review
of the [scheduled installer](../hol-rows-568-715-v3/README.md).
The result and review pins remain unset. Both the driver and the
[independent reviewer](review.py) must be bound to the observed digests.

The [source](runner-static.json) and [independent](offline.json)
previews agree on [19 fields](compare.log), including the original
plan, observer and continuation. The [30 driver and regression tests](runner-tests.log)
and [16 independent tests](tests.log) passed. These are source and
fixture checks only.

The 286 original rows 716 through 1001 cover 776 exports and 98
declarations. If fully reviewed, they occupy initializer positions
712 through 997 in the [dependency order](../hol-semantic-order-v1/README.md).
Rows 603, 604, 606 and 612 remain outstanding through this segment.
No new replay has been launched for these rows.

`proof_acceptance=false`, `full_port_complete=false`.
