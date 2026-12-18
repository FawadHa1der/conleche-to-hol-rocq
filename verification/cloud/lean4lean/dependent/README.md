# Dependent observers and Lean4Lean injectivity

This branch studies the four fields of [DefEqInjectivity](https://github.com/FawadHa1der/lean4lean-to-rocq-hol/blob/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq/PatternConfluence.v#L650-L673)
in the pinned Rocq port. The initial target is `venv_empty`. Arbitrary well-formed
environments can add equations contradicting head separation, as shown in
[InjectivityPreservation](https://github.com/FawadHa1der/lean4lean-to-rocq-hol/blob/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq/InjectivityPreservation.v#L42-L68).
This work is separate from the paused con-leche and con-agua release audits.

## First reductions

* [StrengthReduction](StrengthReduction.v) characterizes the entire fourth field by
  conservativity of adding a single oldest variable of type `Π X : Sort u, X`
  for scoped endpoints. The proof simulates an arbitrary insertion by applying
  that variable to the inserted type. Removing this last assumption remains open.
* [StratChain](StratChain.v) maps equality of types at any sort to equality
  of `Π _ : T, ⊥` at literal Prop. This lets two conversions at different
  universe levels compose before cancellation. The uniqueness theorem here
  **requires** cancellation and sort injectivity.
* [Nest](Nest.v) gives actual typing and congruence proofs for nested products
  with de Bruijn variables. Variables used as types must have a sort in the
  original context. Their observation uses independent proposition probes.

## Replaying the research branch

The [manifest](pins.json) extends the [previous comparison](../README.md).
Run from this repository's root, with a checkout of the LeanPort repository at
the pinned revision, the pinned Linux toolchain and an unused build path.

```sh
python3 -B verification/cloud/lean4lean/dependent/check.py /path/to/lean4lean-to-rocq-hol /path/to/new-build
```

The driver checks source hashes, runs supervised compiles and assumption
queries and recursively checks all modules. A closed proof of an implication
does not supply the antecedent. No imported kernel file is modified.
