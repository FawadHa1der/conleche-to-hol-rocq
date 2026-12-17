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
