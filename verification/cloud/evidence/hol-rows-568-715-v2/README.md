# Bounded proofs of the first installer relation

The [first replay](../hol-rows-568-715-v1/README.md) exhausted the
stack during Source_fueled_run. Apply cases only to the outer
relation in the NIL and CONS equivalences. For FIXED_FOLD, pass
the induction hypothesis explicitly to the recursive premise of
the introduction rule. The [three edits](../../hol_irun_tactics.py)
apply to one staged copy. All archived and project sources are
unchanged.

The [driver](../../hol_knot_irun_retry.py) retains the six predecessor
checks and imports the original recipe. Both reconstruction and
execution check the original and staged bindings. The [separate
review](review.py) uses the original independent selector, checks
the [staged file](source_fueled_run.ml) by theorem and reconstructs
the command inputs. The three added controls are the retry driver,
staging helper and [monitor](../../hol_irun_retry_exit.py).

The [driver tests](runner-tests.log) and [review tests](tests.log)
passed. Both source previews agree on [22 fields](compare.log)
including the plan, observer and continuation. The [full preview](preview.json)
also passed. A local post-preview assertion compared the initial
input count to the final runtime count and left check-preview.log
empty. The [corrected comparison](verify-preview.log) confirms
4,496 initial inputs, up from 4,493. The runtime inventory test
expects 6,653 after staging and compilation.

Run the [isolated diagnostic](../hol-row-568-focus-v1/README.md)
first. For full replay use the original six build and review arguments
with the new monitor and driver and a fresh v2 build directory.
Reconstruct with the same driver and --check. Save checked-replay.json
and run review.py --last 715 --version 2 only after success.
No new replay credit. `full_port_complete=false`.

## Runtime admission

The [prefix check](inspect-start.log) matched the preview and the
first 138 command receipts in sequence, including each output and
subsequent input map. The [saved request](request.gz) contains
6,653 runtime inputs. The [driver prefix](driver-prefix.gz) and
[admission](admission.gz) are preserved separately. This checkpoint
claims no runtime result.

## Incomplete replay at row 603

Command 139 initialized Source_fueled_run and reached its 36th
new source, Source_container_generated_history. HOL rejected the
definition with nine unbound names. See the [failure inspection](inspect-failure.log)
for the precise diagnostic. The [monitor](verify-driver.log) recorded
a normal driver exit with code 1. The runtime exited 2 after 1,336.30
seconds and peaked at 666,558,464 sampled bytes. Its prefix, admission,
request, 6,653 inputs, receipt and evidence hashes were checked.

The [archive](build.tar.zst.sha256) matches the [3,134 original entries](verify-archive.log).
No audit, reconstruction or review succeeded. Keep both failed attempts.
Resolve the definition dependencies before another replay. No new sources
are credited. `proof_acceptance=false`, `full_port_complete=false`.
