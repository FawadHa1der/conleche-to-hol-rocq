# When does one typing force all the others?

[Exact.v](Exact.v) studies the standalone calculus of [Arrows.v](Arrows.v).
Write B for leaf zero and I for the identity annotated with B. A mono tree
has only B leaves. Compilation annotates every binder with B.

For any equivalence R respecting arrows, `identity_test` and
`identity_universal` prove three statements equivalent.

* I has type B.
* B and B → B are related by R.
* Every closed compiled term has every mono tree type.

For the least such recursive congruence `eqT`, `normal_forms` decides conversion
by folding B → B from the bottom up. The fold preserves arrow cancellation
(`recursive_cancels`). The resulting `exact_spectrum` is sharp. A compiled term
has type T in the empty context exactly when it is closed and T is mono.

## Why the choice of witness matters

`exact_coherence` characterizes uniqueness of typing up to R by cancellation
of codomains at a **fixed** domain. Under that condition, `witness_test` lets
any single term with types B and B → B in the same context force universal
typing. Without it, `failure_of_preservation` gives a congruence where I I
has every tree type but its reduct I lacks B.

`probe_test` characterizes preservation on the open redex (λx:A. y) z
by codomain cancellation even across **different** domains. This implies
coherence (`safe_coherent`). The converse fails for conversion by equal
total leaf weight (`coherent_unsafe`). This probe tests only constant
functions. Full subject reduction and correspondence with LeanPort are
separate questions.

## Replay

Run `sh check-exact.sh` with Coq 8.20.1. The [recorded log](check-exact.log)
includes both input SHA-256 hashes, five assumption queries from Arrows,
thirteen from Exact, and the recursive kernel summary for Exact.

The [compressed original](check-exact.log.gz) preserves the checker's
exact output, including spaces on otherwise blank lines. The text
copy strips those trailing spaces. A separate replay of the same inputs
matched the decompressed log byte for byte.
