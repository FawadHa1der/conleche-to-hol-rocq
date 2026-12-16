# Focused HOL Light row 116 trials

The [prior trial](../hol-comparison-focus-v1/README.md) stopped at
SOURCE_KNOT_PROOF_TYPE_MONOTONE. The two [candidates](candidates.tar.gz)
specialize the bind rule using explicit operands. The second also
replaces the broad proof search for the right-hand simulation with
a direct application of the comparison theorem.

The [static comparison](prepare.py) kept the 16 declarations of the
proof-irrelevance file, 17 selected theorem statements across rows 115
and 116, the 87 prerequisite proofs and the order of 472 trace labels.
Two source line numbers change by five. See [results](prepare.log).
The archive uses the original working directory
`/workspace/.proof-native/hol-beyond-110/future`. Run the comparison
there with the checkout's `verification/cloud` on `PYTHONPATH`.

No HOL execution is claimed by this comparison. Registration remains
at row 110. `full_port_complete=false`.
