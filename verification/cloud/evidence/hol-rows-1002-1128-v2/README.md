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

## Bind the accepted decoder

The [independent decoder review](../hol-rows-716-1001-v3/component-review.json)
passed. The accepted result is `6468eabf79dc25d1e1b5543dab689dce5bbf4feaf40f57b432cab49a39cdf3e1`
and the review digest is `7c65f46546b11ea182351808c12226f5d049b2152b6363e2acd790f04e0f73a9`. Both the history
driver and the independent reviewer now require them. Repeating the
[source preview](runner-static-bound.json) and [offline reconstruction](offline-bound.json)
gave byte-identical output. All [16 driver tests](runner-tests-bound.log)
and [20 independent tests](tests-bound.log) passed again. This binding
does not add any history replay credit.

## Disk admission

The monitored [launch](driver-start.json) checked the predecessor
and staged 8,969 inputs. The [first disk check](driver.log) rejected
execution because less than 8 GiB was free. No compiler, link or
runtime commands started. The [exit](driver-exit.json) and
[archive](verify-archive.log) preserve the attempt. It adds no
mathematical coverage. Use a fresh build for the next attempt.
