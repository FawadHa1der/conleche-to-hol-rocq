# Which two-branch recursor gets admitted?

The [rank-one separation](../bounded/README.md) and [safety reduction](../safety/README.md)
use a declarative history. The executable inductive compiler in the
[pinned LeanPort source](https://github.com/FawadHa1der/lean4lean-to-rocq-hol/blob/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq/Inductive.v)
checks a different condition. We can now compare them on the same
two-constructor proposition.

The ordinary executable path generates a recursor with its motive in
**Prop**. Supplying the rank-one version gives `Reject MalformedDeclaration`
for **every positive fuel**. More generally, with these three fixed
input declarations, all successful runs produce the identical environment
even when the supplied list of recursors is arbitrary.

## The executable tests

* [Fixture.v](Fixture.v) supplies a nonprimitive B : Prop with two
  nullary constructors L and R. It writes the expected type, the
  metadata and both branch bodies separately from the generator.
  [Fuel.v](Fuel.v) proves the exact result of `derive_inductive` and
  `admit_inductive` for every fuel in the empty environment. At zero
  both decline with OutOfFuel. One unit already suffices.
* [Gate.v](Gate.v) characterizes the actual `large_elimination` test
  for any mutual block of at least two types, or a single type with
  at least two constructors. It returns true exactly when the block
  universe is positive at **every** assignment. False directs the
  compiler to generate small elimination. If the universe can be
  zero, a true result requires a single type with at most one
  constructor. This necessary condition does not discharge the field
  checks for the one-constructor case.
* [Generated.v](Generated.v) proves `recursor_independence` for
  **arbitrary ordinary inductive blocks**. Fix the input environment,
  inductive and constructor declarations and fuel. If two lists of
  supplied recursors both pass `admit_inductive`, the resulting
  environments coincide. A candidate can affect success. The types,
  constructors and recursors in the output come from the generator.
  The proof uses the actual code paths through `prepare_inductive`,
  `gather_specs`, `derive_inductive` and `verify_members`.

## Connecting the two descriptions

[Project.v](Project.v) reads the four signatures and two executable
branch bodies. It uses LeanPort's own universe translation. Binder
names disappear and the generated recursor name B.rec is mapped to
the earlier example's fourth name. For these nullary branches the
adapter supplies the left-hand call and the result type of each
declarative equation. The executable rule supplies the constructor
and right-hand expression. `project_block` proves exact equality with
the earlier `Elim.decl` for any translated level, including a proposed
recursor with extra universe parameters. Projection by itself makes
no claim about admission.

[Boundary.v](Boundary.v) varies the motive level in both the signature
and the rule bodies, and varies the proposed universe parameters.
The following comparison fixes the empty environment and the B, L, R
declarations. The table uses positive fuel.

| Proposed motive | Executable result | Projected declarative theory |
|---|---|---|
| Sort 0, no parameters | Accept | Injectivity and parallel beta soundness |
| Sort 1 | Reject | All translated programs inhabit every proposition |
| Sort (imax 1 0) | Reject | Injectivity holds since imax 1 0 is always zero |
| Any nonempty parameter list | Reject | Depends on the actual motive level |

The third row illustrates why rejection alone cannot be evidence of
semantic unsafety. Generation fixes the actual syntax for this fixture.
`universal_rejected` proves that every translatable proposal giving
universal program typing is rejected at positive fuel. Conversely,
`generated_safe` projects the environment produced by **any** successful
recursor list for B, L, R to a well-formed declarative history with
injectivity, parallel beta soundness and no universal program typing.

## Scope and replay

These theorems concern the Rocq definitions of a pinned port. They
leave the general correspondence for safe inductives, nested declarations,
all environment soundness obligations, and comparisons with production
Lean open. In particular the adapter is specific to the example. No
conclusion about arbitrary Lean kernels follows from the declarative
counterexample.

Follow the [combined replay guide](../REPLAY.md). The incremental
[admission archive](../../evidence/lean4lean-admission-v1/) extends the
[census](../safety/SMALL.md) with the original LeanPort.Inductive
module and the six new Joint modules. `full_port_complete=false` and
`proof_acceptance=false`.
