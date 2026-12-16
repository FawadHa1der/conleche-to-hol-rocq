# HOL equality diagnostics for rows 134–137

The [selector](diagnose_batched.py) covers row 134, row 135, the
first four proofs of row 136 and the first proof of row 137. These
17 targets share 231 prerequisite proofs in a 716-event sequence.
The memo wrapper and dependent knot proofs need the full structural
arguments in the [full replay](../hol-rows-111-166-v3/README.md).
This selection does not insert assumptions to replace those dependencies.
A failed selected proof blocks its dependent targets. Independent
proofs can still be diagnosed in the same process.

The [five tests](tests.log) check the eight selections, exact dependencies,
quoted statements, pins and failure traces. Use the archived directories
in their original positions under `/workspace/.proof-native`. From the
repository root, reproduce the static check with the following commands.

```sh
export PYTHONPATH="$PWD/verification/cloud"
n=/workspace/.proof-native
python3 -B "$n/hol-eq-next/test_batched.py" -v
python3 -B "$n/hol-eq-next/diagnose_batched.py" --case all \
  --candidates "$n/hol-prop-next"
```

The separate `--execute` option starts an actual supervised diagnostic.
Each trial archive contains the build, Linux evidence, candidate inputs
and selector. Compare the sidecar digest from the repository root.
The [review](review.py) rechecks command receipts, input digests,
the target dependency order and each event. End-to-end loading and
registration remain separate. `full_port_complete=false`.

## Trial A

The [first run](eq-a.log) passed all ten row 134 targets, row 135.1
and rows 136.1–2. Row 135.2 failed with `ACCEPT_TAC`. The command
hit the 120-second cap during row 136.3. The [review](review-eq-a.json)
verified 712 successful events and 1,748 runtime inputs. The earlier
[full failure](../hol-rows-111-166-v3/diagnosis.json) is preserved.

## Trial B

The [second run](eq-b.log) kept the passing row 134 proofs and the
first two row 136 proofs unchanged. The new row 136.3 tactic uses
explicit cases and fuel witnesses and passed. The new trial reached
the end of the selection in 69.240 seconds. The [review](review-eq-b.json)
confirmed 15 target successes, the `seqapply` failure at row 135.2
and the corresponding block at 136.4. The earlier timeout remains
recorded. The last independent proof at 137.1 passed.

## Trial C

The [third run](eq-c.log) replaced the fixed-length case split by
a split on the four input predicates. The trace now identifies the
extra hypothesis introduced by splitting the negated conclusion in a
pure branch. The [review](review-eq-c.json) again found 15 successes,
one failure and one blocked proof.

## Trial D

The [fourth run](eq-d.log) restricted assumption decomposition to
the antecedent in the pure branch of 135.2. All 17 targets passed,
including the previously blocked proof at 136.4. The runtime took
67.393 seconds. The [review](review-eq-d.json) verified both receipts,
1,749 runtime inputs and all 716 events through `B113_END`. The
[selection](selection-eq-d.json) replaces tactics in 14 of the 17 proofs.
To check the passing candidates use the same command above with
`--candidates "$n/hol-prop-d" --candidates "$n/hol-eq-body-a"`
as the two candidate arguments. No new registry entry is claimed.
