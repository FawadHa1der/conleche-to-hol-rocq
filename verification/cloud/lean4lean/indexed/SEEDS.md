# Sharing a name changes the round budget

A checked program can exhaust LeanPort's normal round limit at every
fuel setting. The same program returns the identity at eager fuel 3.
There are two reasons to pay attention to the exact construction.

* In the [finite alias fragment](SeedGraph.v), typing changes the
  smallest such example. The sharp sizes are **632 raw** and
  **633 well-typed** in the measure below.
* Allow just one more form of stored function, composition with
  itself. [Seventeen declarations](doubling/Doubling.v) and one
  call already separate the policies. The number of rounds grows
  exponentially even as the required recursion depth stays bounded.

Neither separation asserts a disagreement between two returned values.
The public checker distinguishes a decline from a type error. No
example here supplies an ill-typed term that passes checking in a
certified LeanPort environment.

## What is measured

Let B be the bottom proposition and C = B → B. The local programs
are lambda terms with arbitrary finite arrow-tree binder labels
over B. [SeedGraph](SeedGraph.v) adds bare names and unary calls
of named functions. A name may stand for a stored program, including
a spine of calls ending in another name. A function is an identity,
a function returning a closed local program, or an alias for another
such function. Ordinary monomorphic lookup must agree with the supplied
finite expansion. Repeated occurrences can share one declaration.
A scoped local tail may also refer to unvalued bound slots. The
[reader](SeedGraph.v) recovers the declarative expression.

For the two bounds let N be **all declarations in the table**. Let K
count the unary global call sites in the expression and the stored
bodies. [SeedMeter.sites](SeedMeter.v) follows the leading spine
`EApp (EConst n []) x`, adding one and continuing at x. Add that
number once per stored value, including unused entries. This counts
all the relevant sites in this grammar. A bare alias contributes
no call. Neither local lambda size nor internal beta work enters
this count. The size is N+K. This is a specific measure of shared
syntax, independent of names' byte lengths.

The cost is the number of `WhnfContinue` transitions before the final
local evaluation, sealed head or native refusal. At least one more
round is needed to see the result. Normal and eager limits are
100,000 and 1,000,000. Repeating a public call with more depth fuel
cannot increase either limit.

## Exact maximum number of continuations

| Source | Bound | Hypotheses for the bound |
|---|---:|---|
| Raw | N(K+1) | Finite linked expansion |
| Typed | N max(1,K) | Also a chunked, certified history and declarative typing in a tree telescope |

Here N max(1,K) denotes multiplication. Both maxima are attained for
every N ≥ 1 and K ≥ 0 in [SeedAttain](SeedAttain.v), using certifiable
tables. There are no global calls in a linked expression over the
empty table. The typed bound allows any declarative result type.
The numeric claims count continuations in the plan, even when a
policy would cut off the execution earlier.

**Raw bound.** [SeedBudget](SeedBudget.v) proves that the unfolded
prefix of an operator contains no duplicate name. A repeated name
would have to have both the same remaining prefix and a shorter one.
An assumption has no observable payload and stops the count.
Each global call thus costs at most N. Independently,
[SeedMeter.canonical and distinct](SeedMeter.v) show that expanding
bare names through stored spines visits each contributing declaration
at most once. Raw syntax and visible lookup determine this list even
when a finite presentation supplies extra data for a sealed head.
The stored sites therefore fit within K and bare unfolding adds
at most N. [SeedProduct.product](SeedProduct.v) combines the budgets.

**Where typing saves a whole traversal.** Follow open bare names
and arguments to the [last syntactic call](SeedInner.v). This static
path may overcount when an outer head erases its argument. The open
prefix of that last operator and the entire bare-name expansion have
[disjoint names](SeedDisjoint.v).

1. A bare name leading to a further call cannot occur along an
   operator alias path. The latter ends at a local lambda or stops
   unfolding. Lookup fixes the stored body.
2. After the last call the operand may unfold bare names. Its type is
   the domain A of the operator. Every open alias of that operator
   has the operator's arrow shape A → R by the history equation and
   [rigidity](SeedCover.v). Overlap would identify A with a tree
   containing A as a proper subtree. This uses interpreted shapes,
   since bottom labels forget leaf indices.
3. The two lists together use at most N entries by
   [SeedUnion](SeedUnion.v). Charge all other calls at N and this
   last call together with every bare name at N. With no call,
   only the bare names contribute. [SeedLast](SeedLast.v) and
   [SeedSharp.typed](SeedSharp.v) give the bound.

**Witnesses.** Install one identity at C → C and N−1 successive
aliases to it. For K positive, apply the top name K times to the
local identity of type C. That costs KN continuations. With K zero
use the bare top name. For the raw bound, feed the bare top name
through all K calls. Now every declaration is used in the operand
as well. For K positive [SeedOverlap](SeedOverlap.v) proves that
this self-application fails public checking at *every* candidate
type and fuel, and is ill-typed in every certified realization.
At low fuel inference declines. With adequate fuel it rejects
`TypeMismatch`.

**Minimum separation.** If normal never succeeds but eager succeeds,
[SeedSharp.necessary](SeedSharp.v) forces at least 100,000
continuations. The residual is common to both modes. At raw size ≤ 631,
N+(K+1) ≤ 632, so N(K+1) ≤ 316² = 99,856. At typed size ≤ 632,
NK ≤ 316², and the K=0 case costs at most 632. With N=316, K=316
raw or K=317 typed, the count is 100,172 and the return takes 100,173
rounds. [SeedAttain.minima](SeedAttain.v) uses the **same table**
admitted at fuel 2. [SeedSwitch.witness](SeedSwitch.v) checks the
typed example at 2 and characterizes both public evaluators at every
fuel. The lower bounds now range over the full stated grammar,
extending [the construction-specific calculation](SeedTower.v).

## What happens at every fuel

[SeedCost](SeedCost.v) carries a depth floor, a continuation count
and a terminal action. The floor is measured after the outer successor
of depth fuel. Bare lookup costs zero, inspecting an application costs
one and a pending beta on this round costs one more. Unfolding an
alias starts a fresh round without carrying a previous beta surcharge.
These charges combine by maximum. [The floor is at most two](SeedCost.v)
before local evaluation, whatever the length of the expansion.

The terminal action is one of three possibilities.

* Evaluate a labelled local term at the remaining depth, with the
  pending beta charge applied once.
* Return an actual residual without inspecting the suffix. This can
  be a bare name or an application headed by an opaque entry.
* Decline with `UnsupportedExpression`. A reached native Bool or Nat
  reduction name applied to a **syntactically bare** constant triggers
  this case before unfolding, even on an opaque declaration.

[SeedStep](SeedStep.v) and [SeedRounds.source_cost](SeedRounds.v)
identify the concrete loop result for every depth and round count.
[SeedImage.method and public](SeedImage.v) specialize to the two
checker modes and public `whnf`. At some depth a value is returned
exactly when the continuation count fits strictly below the mode
limit and the terminal action produces it. The local alternative is
characterized by a raw weak-head path and a normal endpoint.
[SeedTyped.halts](SeedTyped.v) turns that case into weak-head halting
after label erasure.

### The universal computation claim

In the shared tower use the top name K positive times around **any**
closed untyped lambda term with arbitrary arrow-tree labels whose
erasure recovers it. [SeedScott.trace](SeedScott.v) identifies the
exact raw output image. At some fuel, acceptance is equivalent to

    KN < mode limit    and    the erased input weak-head halts.

[SeedScott.classifier](SeedScott.v) sharpens the Scott test. A
closed internal candidate satisfies the stated two-branch observation
condition exactly when the budget is exhausted. Then every observation
fails and the test is vacuous. When the path fits, the earlier Scott
diagonal applies. With N=316 and K=317 [SeedSwitch.switch](SeedSwitch.v)
turns off every normal observation while eager observations still
reflect halting on every closed input. This is an operational theorem.
The table is certifiable. Only the separately checked instances have
the typing conclusion. Arbitrary typing in [One value, many types](../arrows/README.md)
still needs the bad selector hypothesis.

### From accepted histories to successful returns

[SeedInfer](SeedInfer.v) computes exact inference and checking results.
Inference stops at visible headers. [SeedCheck](SeedCheck.v) identifies
the declarative principal type and the acceptance conditions under
certification. [SeedEqualRaw](SeedEqualRaw.v) handles the Bool.true
name edge case. An ordinary installed entry cannot also supply the
constructor required for the probe. [SeedEqual](SeedEqual.v) gives
the exact `check_defeq` decision and fuel threshold, with independent
expansions on the two sides.

[SeedAdmit](SeedAdmit.v) and [SeedBatch.replay](SeedBatch.v) concern
monomorphic valued requests whose closed bodies have finite links into
the prefix available at each step. The starting table must have the
specified chunk structure. Realizability of that table together with
public batch acceptance is equivalent to the prescribed final table,
its certifiability, permission of the names and the maximum of the
individual charges fitting the fuel. The reverse implication recovers
freshness from the history. This is a conditional bridge. A program
that discovers expansion witnesses for arbitrary inputs is still missing.

[SeedRetain](SeedRetain.v) transports dependencies across fresh
insertions. [SeedPublic.admission](SeedPublic.v) obtains one certified
final environment in which **every submitted body checks again at the
original batch fuel**. Each body and each corresponding bare name
satisfies the typed reduction result. It also applies to subsequent
linked, checked expressions in tree telescopes.

* Eventual success is equivalent to fitting the round limit and
  avoiding the native refusal. No extra termination premise is needed.
* Every returned value is linked, definitionally equal to its source
  at the checked type, and has exact public rechecking and conversion
  thresholds. [SeedDelta](SeedDelta.v) recovers unfold equations
  from history. [SeedFold](SeedFold.v) composes them with a typed
  beta step. [SeedTyped.preserve](SeedTyped.v) then uses the earlier
  local normalization and preservation theorems.

## Beyond aliases

[Doubling](doubling/Doubling.v) imports only the standard library and
LeanPort. Install functions of type C → C, starting with F₀ x = x and
then Fᵢ₊₁ x = Fᵢ (Fᵢ x). Submit Fⱼ applied to the identity at B.

For every j and every depth at least 3, [compose and exact](doubling/Doubling.v)
prove that the evaluator returns the identity iff it has at least
2^(j+1) rounds. Otherwise it declines for lack of fuel. The continuation
count satisfies w₀=1 and wᵢ₊₁=1+2wᵢ. After unfolding a lambda the
round that performs its beta contraction can also perform the next
delta. The induction therefore tracks an optional pending beta and
a continuation of arbitrary known price. Each level composes the
preceding price twice, then adds one.

The concrete j=16 table passes `check_declarations` from empty and
the expression passes `check`, both at fuel 2. It takes 131,072
rounds. [separation](doubling/Doubling.v) proves normal exhaustion
at every fuel and eager success exactly from fuel 3. No minimality
claim is made here. This operator has a free bound argument inside
two calls, so it lies outside the finite alias grammar. The proof
uses public executable checks. A declarative certified-history
construction for these open lambda bodies remains to be done.

## A smaller finite test with varying call counts

The [fanout experiment](doubling/fanout.mjs) lets each new body
apply its immediate predecessor a positive number d of times.
The first entry is the identity. The input invokes the last name
several times. Charge one per declaration and one per call site,
**including sites inside the stored lambdas**. The choice
`[0,2,3,3,4,4,4,4,4]` uses nine declarations and 28 stored calls.
Four final calls give size 41.

A dynamic program and an enumeration of 102,334,155 candidate chains
agree on a maximum predicted 96,596 continuations at size 40 and
128,340 at size 41. An explicit call stack reproduces the latter
count. This is evidence for a new recurrence, restricted to chains
of powers of the predecessor. No optimality theorem for this grammar
is claimed.

[Fanout.v](doubling/Fanout.v) directly tests this particular chain
against LeanPort. Public batch admission and the input type check
succeed at fuel 2. At fuel 3 normal WHNF declines for lack of fuel
and eager WHNF returns the identity. Those four finite conclusions
are independent of the numerical optimizer. They do not prove the
predicted number of rounds or quantify over fuel.

## Finite controls

[seedcalls.mjs](seedcalls.mjs) compares a raw unary evaluator using
beta substitution with a separate profile predictor. It checks
96,118 terms at 30 fuel and round settings each. The 28 long boundary
tests exercise the predictor alone. Examples include the following.

* Two forwarding operators I and N have the same extensional behavior
  on a local identity. N carries the native Nat name. On a bare X,
  I(N X) exposes the unsupported native call, while N(I X) first
  sees an application and succeeds. The crossing through two aliases
  G → F → N still reaches the native hook on X.
* Naming a local tail with two beta steps trades depth for rounds.
  Applying I to the local tail costs depth 4 and two rounds. Applying
  I to its stored name L costs depth 3 and three rounds.
* A sealed outer operator returns the input with the bad suffix
  intact. Several closed erasers in the tests return nonlocal
  expressions, a further extension beyond the main proofs.

The generator also exports 179 Rocq examples. These cover 34 admitted
declarations, three negative requests (self, forward and duplicate),
91 vectors of 26 observations and 84 pairs of checking and conversion
results. Seven omega cases carry no typing claim. Both direct
replays closed the examples. These are finite checks, separate from
the generic results above. [rounds.mjs](doubling/rounds.mjs) compares
525 explicit stack simulations with the exponential formula and
searches the two proved numeric envelopes up to size 633.

See the [replay guide](REPLAY.md) for commands and evidence.
`full_port_complete=false` and `proof_acceptance=false`.
