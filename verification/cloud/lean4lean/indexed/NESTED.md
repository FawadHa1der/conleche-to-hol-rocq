# What a successful Direct reduction guarantees

The public weak-head evaluator may call itself on a recursor's major
premise, enter a branch, consume more arguments, unfold a definition
and encounter another recursor. [NestedPublic.reflect_public](NestedPublic.v)
recovers a typed equation and an exact fuel threshold directly from a
successful public call in the following fragment.

* The executable environment ds has a certified chunk history with
  declarative environment E. The generated Direct recursor and
  constructor entries are present, its owner fails the check for an
  unindexed structure, and every other lookup is inactive for recursor
  and quotient dispatch.
* The source e reads as X under ps and local depth d. Slots below d are
  assumptions. There is no passivity gate on e, its arguments or its
  reducts. There is no comparison test on recursor indices.
* Suppose `whnf f ds ps g e = Accept y`. Then y is readable as Y and
  there exists a positive m ≤ f such that **every** public fuel below m
  declines with `OutOfFuel`, and **every** fuel from m onward returns
  exactly y. The input need not be typable for this operational result.
* Y satisfies LeanPort's declarative `VWHNF` for the empty pattern
  environment. In any well-formed context G, whenever X has type T,
  **X ≡ Y at that same T**. This uses a typing of the source. The
  evaluator's success alone supplies none.

The result concerns the pinned normal reduction policy. It gives no
termination guarantee. The [previous round-limit example](HEAD.md)
explains why searching by increasing depth alone can be inconclusive.

## Two independent resource bounds

For a fixed top-level round allowance r and predecessor depth k,
[NestedPublic.rectangle](NestedPublic.v) shows that one successful
internal loop fixes *all* responses. The success set consists exactly
of pairs with r ≥ R and k ≥ D. Outside this region the loop declines
for lack of fuel. The answer y, R and D are unique. The public entry
point uses 100,000 rounds and actual depth k+1. Recursive major calls
also have their own normal round limit regardless of r.

[NestedPlan](NestedPlan.v) records a triple (H,L,R). H measures the
first round's predecessor depth, L the maximum needed after the first
unfolding, and R the number of outer rounds. D = max(H,L).

| Step | First depth H | Later depth L | Rounds R |
|---|---:|---:|---:|
| Finish on a head costing d | d | 0 | 1 |
| Unfold such a head and continue with b | d | D(b) | 1 + R(b) |
| Contract a head beta batch and continue with b | 1 + H(b) | L(b) | R(b) |
| Compute major a and dispatch to branch b | max(1 + D(a), 2 + H(b)) | L(b) | R(b) |

The fourth row follows from [NestedCore.through](NestedCore.v).
The major gets one less unit of depth. Dispatch and the generated
right-hand side consume two units on the branch path. Only the first
branch round pays that cost. After unfolding a transparent head the
outer loop supplies the original predecessor depth again. Adding the
two children's costs, or adding the branch overhead to every later
round, can overestimate the least fuel.

[NestedStuck](NestedStuck.v) treats a neutral major separately. If
dispatch finds no matching constructor, the core returns the original
application, even when the recursive loop changed the major internally.
The recursive call can still determine the least fuel.

## Why the inverse direction works

[NestedLoop](NestedLoop.v) proves that a finite plan transports every
typing. A beta batch uses the existing typed substitution theorem.
A transparent unfolding uses the equation from the actual history.
At Direct dispatch, [family cancellation](FAMILY.md) allows the
constructor field in place of the supplied index. It covers dependent
motives and arbitrarily many trailing arguments.

[NestedActive](NestedActive.v) inverts a saturated application.
[NestedReflect.cores](NestedReflect.v) uses strong induction on
predecessor depth to recover a plan prefix from **any** successful
core run in the fragment. The major can use all its own rounds at
smaller depth. A successful field dispatch continues at still smaller
depth. For a neutral major the proof recovers the exact cost of
returning the original application. Unsaturated recursors are handled
as unchanged heads. A separate induction on the outer round allowance
connects these prefixes across delta steps. Thus no input certificate
describing the executed path is required.

The [family theorem](FamilyStream.v) itself also permits other generated
blocks in the stream. The operational inversion above uses the more
restrictive `NestedReflect.only`. In particular, a second accessible
recursor for the dual family is outside the inversion theorem.

## An admitted example with a dependent motive

[NestedStream.install](NestedStream.v) starts with Direct generated
from the empty environment. Any suffix accepted by
[positive preparation](POSITIVE.md) preserves the lookup conditions.
The theorem concludes successful public admission, a certified history,
the project's soundness invariant and the public-run result above.

[NestedExample.all_depths](NestedExample.v) admits two definitions
after Direct and works with x : Prop. Write F for its recursor.

    copy   := λ p : Prop, C p
    again  := copy
    t₀     := again x
    tₙ₊₁   := F (λ i t, B i) (λ p, again p) x tₙ
    eₙ     := F (λ i t, B i → Prop) (λ p h, p) x tₙ (C x)

For **every n**, eₙ is definitionally equal to x at Prop. The result
is a proposition, so proof irrelevance at a common proposition cannot
establish this equation. Each tₙ uses three outer rounds. The final
call uses just one outer round and passes a trailing argument. Its
least public depth is 4 for n = 0, and n + 5 for n positive. The n = 3
call succeeds at 8 and declines at 7. Checked equality with x succeeds
at fuel 30. Source typing uses graded synthesis followed by a typed
sweep exposing the motive's product.

A crossed test supplies x but uses C (B x) as major. At fuel 5 the
raw evaluator returns B x. Raw equality accepts at 20 while checked
equality rejects with `TypeMismatch`. The result of raw evaluation
cannot replace the typing premise.

## A mixed stream outside the inversion theorem

[MixedTrial](tests/MixedTrial.v) uses the seven-event `BodyChecks.ds`.
It proves the lookup restriction fails. Let a function ignore its
argument and return a closed Direct computation. Give it an open dual
recursor application using either the matching or the crossed selector
at a positive level. Public WHNF returns the same point for all fuels
from 5 upward and declines below 5 in both cases. Checked equality
with that point at 24 distinguishes the two inputs. Evaluating the
crossed dual application itself succeeds at 3 while checked equality
against that output reports `TypeMismatch`. This is a control for a
future extension to reached heads. There is no general mixed-run
reflection theorem here.

## Independent checks and scope

`node indexed/nested.mjs --check` executes a small untyped de Bruijn
machine independent of the Rocq sources. Generator trees predict
resource bounds before compilation. The machine substitutes actual
fields and batches consecutive binders. It tests 14,403 generated
terms at 404,671 pairs of budgets, including 6,084 unchanged calls
with a neutral major and 1,591 cases in which later rounds require
more depth than the first. It also checks the example thresholds
through n = 32 and the crossed field. Its local cap is 16 rounds.
These are finite controls and carry no typing conclusion.

The [arbitrary-arrow program correspondence](IOTARUN.md) still has
two separate aspects. Executable evaluation agrees with the erased
program under its stated conditions. Universal typing requires a
declarative hypothesis that the certified admission invariant excludes.
The new preservation theorem concerns actual source typings in a
certified stream. It does not admit a collapsing history.

`full_port_complete=false` and `proof_acceptance=false`.
