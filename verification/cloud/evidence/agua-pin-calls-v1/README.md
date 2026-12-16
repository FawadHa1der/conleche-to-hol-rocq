# Reached pin insertions and slice caller proofs

The [3,415-module diagnostic](verify.json) reused 3,398 objects and
compiled 16 new modules. One source failed. No descendants were
blocked. The [origin inspection](check-origins.log) checked 42,133
files. The [plan delta](delta.json) uses the
[request base](../agua-elf-request-rows-v1/plan.json).

The pin proofs share a path induction over actual calls. They prove
a miss at the persistent push and preserve the target graph. Number,
string, level zero and parameter need no semantic child premise.
Successor needs one existing level handle. Max and imax each need
two. These results still need to be joined with the installation
and worker proofs. They give no recursive kernel credit.

The [callee state repair](../agua-concrete-return-v1/README.md) passed.
Naming the discriminator in SliceReturns cut that step from 56.087
seconds to 0.002 in the two compiler logs. SliceApply now covers 26
of the 28 callers conditional on a cursor invariant at selected
entries. SliceFrontier and SliceBrackets cover initial cursors,
reset, copy and the temporary flag changes in the pi wrappers.
SliceResidue failed on the first arithmetic call at line 79 because
the slot literal was parsed in Z scope. Both slot indices need nat.
`full_port_complete=false`.
