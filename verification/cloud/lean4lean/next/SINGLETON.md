# When a field permits large elimination

A proposition with one constructor can have a field `P : Prop` and
still get a universe-polymorphic recursor. The decisive test in the
[pinned LeanPort compiler](https://github.com/FawadHa1der/lean4lean-to-rocq-hol/blob/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq/Inductive.v#L267-L286)
looks for the opened field as a whole argument of the constructor
result. A beta-equivalent expression can miss this test.

## Three separate runs from the empty environment

[Singleton.v](Singleton.v) fixes the names and spells out the complete
declarations, recursor signatures, metadata and branch bodies. Each
constructor binds a proposition `P`. The field is data since its type
`Prop` itself has sort `Sort 1`, as checked by `nonproof`. These are
schematic readings of the three input pairs.

| Case | Family | Constructor | Generated motive targets |
|---|---|---|---|
| Hidden | `B : Prop` | `Π P : Prop, B` | `Prop` |
| Direct | `B : Prop → Prop` | `Π P : Prop, B P` | `Sort u` for a fresh universe parameter `u` |
| Wrapped | `B : Prop → Prop` | `Π P : Prop, B ((λ X : Prop, X) P)` | `Prop` |

* [`checked_headers` and `singleton_gate`](Singleton.v#L111-L127)
  check the type and constructor stages and compute the branch of
  `large_elimination` for every fuel at least two. The separate
  `k_target` flag is false in all three cases.
* [`convertible_constructors`](Singleton.v#L140-L146) proves that
  Direct and Wrapped have identical family declarations. Given that
  family alone, the port's executable `defeq` returns `Accept true` on
  the two **complete constructor types** at every fuel at least five.
  At the same fuel their large-elimination verdicts differ.
  [`beta_index`](Singleton.v#L132-L135) isolates the inner redex.
* [`generated`, `verdict` and `accepted_iff`](Singleton.v#L77-L97)
  cover every fuel for `derive_inductive` and the two explicit
  `admit_inductive` proposals per case. Below two both paths return
  `Decline OutOfFuel`. From two on the matching proposal succeeds
  and the other yields `Reject MalformedDeclaration`.
  [`recursors_forced`](Singleton.v#L148-L159) covers arbitrary
  proposed recursor lists for these same inputs. Every successful
  result is the generated block in the table.

## What generalizes

[`singleton_exact`](Eligible.v#L128-L149) characterizes the executable
gate when there is one checked type, one constructor and the result
universe can be zero. It permits arbitrary fuel, environments, parameters,
fields and indices. For a Boolean answer, applying parameters, opening
the telescope, inferring field sorts and comparing each level to zero
must all succeed. The answer is true exactly when **every** opened field
satisfies at least one of two conditions.

1. Its inferred sort level evaluates to zero at every assignment.
2. Its free variable occurs literally as one of the arguments returned
   by `split_app` on the opened result.

[`field_zero_exact`](Eligible.v#L40-L49) proves the first comparison
in both directions when it returns a Boolean. [`positive_occurs`](Eligible.v#L154-L171)
forces the second condition as soon as a single assignment makes the
field's sort positive and the gate returns true. A failure to finish
the checks does not count as a negative verdict. The earlier
[branching case](../admission/Gate.v) concerns mutual blocks and
types with multiple constructors.

## Scope and next step

The general theorem examines the full argument list, including the
parameter prefix. To conclude occurrence in the **indices** alone
for arbitrary successful admissions, relate the two openings of the
constructor telescope in [`derive_inductive`](https://github.com/FawadHa1der/lean4lean-to-rocq-hol/blob/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq/Inductive.v#L514-L518).
The constructor checker validates the prefix before constructors enter
the environment. The gate reopens the telescope afterwards, with a new
fresh-name counter. Prove that the prefix is preserved and excludes
the newly opened fields, or find a checked counterexample.

These results concern the pinned Rocq definitions and the stated
synthetic inputs. They give no verdict on submitted project environments,
production Lean, or the safety of arbitrary generated recursors.
The [recursive replay](../../evidence/lean4lean-ranktwo-v1/check.log)
and [manifest](../../evidence/lean4lean-ranktwo-v1/result.json) include
both modules and all 16 of their named assumption queries.

`full_port_complete=false` and `proof_acceptance=false`.
