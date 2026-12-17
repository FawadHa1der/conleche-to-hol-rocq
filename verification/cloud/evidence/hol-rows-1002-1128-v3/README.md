# History replay after restoring disk headroom

[Version 2](../hol-rows-1002-1128-v2/README.md) stopped at disk admission.
Keep the same driver, monitor, input pins, order, source bytes, observer
and policies. The independent [reviewer](review.py) changes only its
build path and accepted version argument. The [driver](runner-static-bound.json)
and [independent preview](offline-bound.json) match their v2 counterparts
byte for byte. All [16 runner tests](runner-tests-bound.log) and
[20 independent tests](tests-bound.log) passed.

The selection covers 131 mathematical sources, including four deferred
rows at the end. Require monitored execution, reconstruction with the
same driver and `--check`, and independent `review.py --last 1128 --version 3`
before accepting any new coverage.

`proof_acceptance=false`, `full_port_complete=false`.

## Reviewed component result

The [monitored driver](verify-driver.log) exited successfully.
The [runtime](inspect-run.log) finished in 2,129.86 seconds.
The [archive comparison](verify-archive.log) matched all 4,282
members. The [reconstruction](checked-replay.json) reproduced the
audit. The [independent review](component-review.json) checked
124 commands, 9,238 runtime inputs, all 261 closed exports, 16
new definitions and the unchanged three axioms and 34 rewrites.

The run added 131 mathematical sources without source changes.
Restoring rows 603, 604, 606 and 612 makes the prefix contiguous
through 1128. It now contains 1,469 mathematical sources and the
registry contains 1,586 units. The remaining catalogue has 289
sources. This component review does not establish end-to-end
correspondence. `proof_acceptance=false`, `full_port_complete=false`.
