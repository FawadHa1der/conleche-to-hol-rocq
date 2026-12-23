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

## How many indices are needed?

The gate scans the full argument list, including parameters.
[`gate_indices`](IndexGate.v#L180-L208) proves a stronger statement
under two explicit conditions. The parameter IDs occupy an earlier
range of the fresh-name counter, and `valid_ind_app` succeeds on the
result of the telescope **as reopened at the gate**. Then a returned
Boolean is true exactly when every field whose sort compares unequal
to zero occurs as a whole index argument. In particular, **the number
of such fields cannot exceed the number of indices** if the answer
is true. [The numbering proofs](IndexGate.v#L37-L104) use the actual
`open_parameters` and `open_telescope` operations. Distinct fields get
distinct IDs, and none can match an earlier parameter.

[Four runs](IndexGate.v#L213-L270) use the same family
`F (P : Prop) (i : Prop) : Prop`, with parameter `P` and one index.
Each constructor binds `Q : Prop` and a second field `h`.

| Second field | Result | Data fields | Large elimination |
|---|---|---|---|
| `h : P` | `F P Q` | 1 | Yes |
| `h : P` | `F P P` | 1 | No |
| `h : Prop` | `F P Q` | 2 | No |
| `h : Prop` | `F P P` | 2 | No |

[`verified_stages` and `index_criterion`](IndexGate.v#L292-L330)
discharge the conditions in all four runs. [`two_data`](IndexGate.v#L332-L338)
excludes both two-data-field cases by counting alone. Generation declines
below three units of fuel. For every fuel from three on, `roundtrip`
checks the generated block and passes its recursor back through
`admit_inductive`. The four recursor witnesses are computed once by
`vm_compute`, and the proofs check the resulting terms by reflexivity.

## From successful admission to a bound on the submitted declaration

The proof now crosses both openings for a class of ordinary inputs.
Consider a single family d with a single constructor c. Strip the
literal Pi binders from the constructor type and peel off the
applications. Assume that the result head is a constant naming d.
There are no restrictions on the field domains or the syntax of the
index arguments. Start with any environment, fuel and proposed
recursor list for which `admit_inductive` returns `Accept`.

[ArityLimit.arity_gate](ArityLimit.v) proves there is exactly one
submitted recursor. Let p be the number of universe parameters of d.
The recursor's universe parameter count is **p or p+1**. In particular,
the gate decision can be observed in the submitted declaration even
if the compiler generated a different name for its new level.

* If the checked result level is positive at every assignment,
  the count is p+1.
* Otherwise the count is p+1 exactly when every data field appears
  literally as an entire index argument. If the count is p+1,
  the number of data fields is at most the index count **in the
  submitted recursor metadata**. The count concerns fresh field
  variables at the gate. It does not count occurrences inside terms.

The word data here means the field's inferred sort did not compare
equal to level zero. A polymorphic level can be zero in some
valuations and still give a data field. `Eligible.field_zero_exact`
justifies this reading whenever the executable comparison returns.

### Why the two openings agree

1. [GateTrace.v](GateTrace.v) extracts the actual calls from successful
   generation. The fresh counter after the family checks is the number
   of parameters plus the total index count. After constructors it has
   advanced by the total field count. The parameters therefore occupy
   a disjoint earlier range. The checker validates the first constructor
   result before adding the constructors to its environment.
2. [Reopen.v](Reopen.v) uses weak-head rigidity of these raw
   inductive heads. The two runs need not produce the same local names.
   Erasing nonparameter free variables to a common dummy preserves
   the exact `valid_ind_app` outcome, including parameter comparison
   and the index restriction on recursive names. The parameter prefix
   stays intact. No typing claim is made for the dummy expression.
3. [GateSpine.v](GateSpine.v) discharges lookup and reserved-name
   conditions from generation. In particular the singleton block
   cannot match either two-constructor primitive exception.
   `admitted_indices` obtains the gate criterion from the direct
   head and success alone. `fixture_limit` applies it to the four
   parameterized examples and arbitrary proposed recursor lists.
4. [Emitted.v](Emitted.v) carries the decision through motive and
   recursor generation. [WireArity.v](WireArity.v) follows the
   name-based lookup, metadata verification and removal of matched
   declarations. It recovers the same name, universe parameter count
   and index count for the unique submitted recursor.

## Why the restriction matters

[HeadGap.v](HeadGap.v) wraps the **entire result** of the original
constructor in the identity at Prop. In the Direct case the result
is now `(λ Z : Prop, Z) (B P)`. Its raw head is a lambda. From fuel
three on, the executable admission accepts the large-elimination
recursor. Wrapping only the index gives `B ((λ Z : Prop, Z) P)` and
requires the small one instead. From fuel seven on the checker
reports these two complete constructor types definitionally equal.
This tests the boundary of the theorem. It does not refute the
index bound on inputs outside that boundary.

For arbitrary singleton inputs [arity_observed](ArityLimit.v) still
recovers the gate bit from the unique proposal, and
[GateTrace.singleton_gate](GateTrace.v) isolates the remaining
obligation to revalidate the opened constructor result. Covering
heads that require reduction, and proving that a generated recursor
implements sound declarative equations, remain separate goals.

The [proof inventory](REPLAY.md) includes the executable statements.
The tests give no verdict on submitted con-leche or con-agua project
environments, production Lean, or the safety of arbitrary recursors.

`full_port_complete=false` and `proof_acceptance=false`.
