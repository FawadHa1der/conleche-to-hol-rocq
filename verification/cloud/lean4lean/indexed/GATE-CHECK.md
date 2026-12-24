# What the public checker learns from a hidden index

Take the [computed Church choices](SYNC.md) in the seven-action
environment `BodyChecks.ds`, with no universe parameters and an empty
term context. The two branch values have the same proposition `truth`.
One is the identity, the other returns its argument after an application
of that identity. Their raw weak-head forms differ.

## One application

Write `k` for the number of identities around the written index and
`j` for the number around the major. The two Church programs choose
independently. Let T be max(9, 5 + k). Each row describes the response
at the stated fuel and every higher fuel. At lower fuel the response
is `Decline OutOfFuel`.

| Operation | Least fuel | Matching choices | Opposite choices |
|---|---:|---|---|
| `whnf` | 3 + j | Selected branch | Selected branch |
| Raw `defeq` against either output | 5 | `Accept true` | `Accept true` |
| `infer` | T | `Accept` the instantiated motive | `Reject TypeMismatch` |
| `check` against `truth` | T | `Accept tt` | `Reject TypeMismatch` |
| `check_defeq` against either output | T | `Accept tt` | `Reject TypeMismatch` |
| `admit` as a theorem at `truth` | T | Extend the environment | `Reject TypeMismatch` |

[SyncFilter.family](SyncFilter.v) follows the actual conversion of the
carrier applied to a computed index against the fibre of the major.
In the comparison of the arguments the proof test needs six units
inside the call. The cheap weak-head callback needs the index program
to finish. Their maximum yields max(7, 3 + k). The carrier comparison
adds one, and checking the final application adds one.
[SyncDetect.infer_call](SyncDetect.v) also checks the other arguments.
Structural recursion within `infer_step` reuses its budget at every
padding identity. Checking a program and forcing its value can have
arbitrarily different thresholds.

For example take k = 8, j = 14. Evaluation first returns a branch at
17. At 13 the checker can already accept the matching theorem, or
reject the mismatch. Conversely j = 0 fixes evaluation at three for
unbounded k. Raw conversion uses inference in the mode for operands
assumed already typed. The constant motive makes the proof comparison
succeed even on a mismatch. This is why using `defeq` alone would give
a false positive. [GateEquality.checked](GateEquality.v) includes the
initial public inference checks.

## Many gates, including discarded subtrees

Use any [binary layout](GatesMask.v) with at least one fork. Give every
fork its own k, j and choice b. A Boolean mask in preorder flips the
written choice independently at each fork. Leaves may be either of the
two outputs above. This specializes the more general [gate language](GATES.md).

The checker inspects indices in **postorder**. Visit the left subtree,
then the right, then the parent. Stop at the first flipped index. Let F
be the maximum of max(9, 5 + k) over the visited forks, including the
offending one. On a clean word, take the maximum over every fork.
Depth adds no surcharge.

* Below F the checked operations decline for lack of fuel.
* From F onward the first bad index forces a type mismatch. No fuel
  is required for any later index, including the parent's.
* If every index agrees, inference returns the root motive applied to
  the written index and major. The theorem is admitted at all fuels
  from F onward.

[GateMinors.recurse](GateMinors.v) derives the evaluation order from
the application spine. [GateBill.inference and correct](GateBill.v)
prove the response and relate success to agreement at every node.
[GateEquality](GateEquality.v) proves both kinds of equality result
and the public type check. [GateAdmit.bridge](GateAdmit.v) identifies
admission with sufficient fuel and existence of a declarative type for
the reading. `extension` constructs an eighth certified entry from a
passing mask, preserving the declaration history, injectivity,
rebuilding and correspondence of the resulting environment.

## Exactly how much can a failure reveal?

[GateWitness.classes](GateWitness.v) constructs a right spine of N ≥ 1
forks. Each major immediately selects a left leaf. Number the forks
from p = 1 at the bottom up to p = N at the root and set k = 4 + p.
For all 2^N distinct mask terms, evaluation costs three and returns
the same identity. Raw comparison against either branch costs five.
Exactly one term has a declarative type, by
[GatesCount.spectrum](GatesCount.v).

There are **exactly N + 1** admission response sequences if the returned
environment is discarded. A clean word accepts from 9 + N. A word
whose deepest error is at p rejects from 9 + p. Every p occurs and
the sequences are pairwise distinguishable at some fuel. Deeper
errors hide all shallower errors. Counting the first bad bit in
preorder would predict the wrong threshold.

## Controls and scope

`node indexed/gate-check.mjs --check` exhausts all masks on spines
of length 1 to 12 at 180,204 fuel settings. The JavaScript scan is
an independent model of the traversal, with the single-gate costs
supplied. It is not a dependent type checker.

For a direct finite cross-check, run the following from
`verification/cloud/lean4lean` after a [gates build](REPLAY.md).
Choose a fresh file in a separate scratch directory.

```sh
node indexed/gate-check.mjs --emit > "$SCRATCH/Controls.v"
rocq compile -q -Q "$GATES/LeanPort" LeanPort -Q "$GATES/Joint" Joint "$SCRATCH/Controls.v"
```

The generated source has SHA-256
`8e8c22178c3286baa38467878d7c405d7ad45e1bd14eb3ae3803f750b1dd83c5`.
All 102 finite goals compiled by `vm_compute` and reflexivity against
the cached baseline and newly compiled modules. Each compares five
public operations with the model. These scratch controls are outside
the recursive inventory. The general proofs above use no VM samples.

The initial scratch build used the name `GateSpine`. The archive
driver caught an existing baseline library of that name. Renaming the
new proof to `GateMinors` and repeating the compilation with the
original baseline resolved the collision. No old archive changed.

The exact checker formulas use the indicated Church programs,
constant motive, typed leaves, header and environment. General
lambda guards may diverge or miss, and a dependent motive could
expose the major in conversion. The next experiment should replace
the constant motive by a family whose application forces a computed
argument. Test both the checker threshold and rejection order.
