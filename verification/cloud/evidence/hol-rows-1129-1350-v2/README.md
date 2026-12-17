# Split replay following the history retry

The [driver](../../hol_knot_split_retry.py) binds the v2 history
driver, its independent review and the v3 decoder chain. Keep all
222 source checks, 780 exports and 187 declarations in 114 commands.
The observer still checks the type witnesses and all three least
relations, including the rules, induction and cases for each.

The [comparison](compare.log) reproduced both [earlier previews](../hol-rows-1129-1350-v1/README.md)
byte for byte. [16 driver tests](runner-tests.log) and [13 independent
tests](tests.log) passed. These are source and fixture checks only.

Keep `RESULT1128` and `REV1128` unbound until the
[predecessor](../hol-rows-1002-1128-v2/README.md) passes the monitored run, reconstruction
and independent review. Then bind the hashes of its actual knot-result.json
and component-review.json in the driver and [reviewer](review.py).
Run the driver through [the monitor](../../hol_split_retry_exit.py) and
preserve the launch and terminal records. Reconstruct using `--check`
and require a separate `review.py --version 2` check.

`proof_acceptance=false`, `full_port_complete=false`.
