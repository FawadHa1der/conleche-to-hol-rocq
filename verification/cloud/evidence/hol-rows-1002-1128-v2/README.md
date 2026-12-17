# History replay following the decoder retry

The [driver](../../hol_knot_history_retry.py) checks the complete v3
decoder input chain, observer, reversible type maps and prior review.
The source plan still appends rows 603, 604, 606 and 612 after row
1128. The plan covers 131 sources, 261 exports and 16 declarations
in 124 commands. Only successful reconstruction and independent review
can close the gap in contiguous coverage.

The [comparison](compare.log) reproduced both [earlier previews](../hol-rows-1002-1128-v1/README.md)
byte for byte. [16 driver tests](runner-tests.log) and [20 independent
tests](tests.log) passed. These are source and fixture checks only.

Keep `RESULT1001` and `REV1001` unbound until the
[predecessor](../hol-rows-716-1001-v3/README.md) passes the monitored run, reconstruction
and independent review. Then bind the hashes of its actual knot-result.json
and component-review.json in the driver and [reviewer](review.py).
Run the driver through [the monitor](../../hol_history_retry_exit.py) and
preserve the launch and terminal records. Reconstruct using `--check`
and require a separate `review.py --version 2` check.

`proof_acceptance=false`, `full_port_complete=false`.
