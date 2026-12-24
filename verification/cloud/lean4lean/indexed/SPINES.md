# Heterogeneous calls over arrow programs

**Two copies of any block suffice** to predict inference, checking
and admission success at all larger repetition counts. This holds
even if other calls surround the block or a type error occurs inside.
Public equality can distinguish the copies at low fuel.

These results use the pinned Rocq model of LeanPort and the
[bottom interpretation](BOTTOM.md) of [arrow programs](../arrows/README.md).
Every leaf denotes ⊥. No selector collapse is assumed.
Keep `full_port_complete=false` and `proof_acceptance=false`.

## Exact public results

List the calls outermost first, so `[O, M, I]` means O(M(I(t))).
Each name resolves to a monomorphic declaration with the specified
translated arrow signature. Names may repeat and the list can be
empty. The local program t uses variables, annotated lambdas and
applications over a translated telescope of assumptions. It may be
ill-typed or contain loose variables.

[SpineInfer](SpineInfer.v) analyzes t then applies
[BottomCost.supplied](BottomCost.v) from the inside out. At a head
A → B with incoming internal fuel cost k, the rules are

* Propagate a failure at cost max(1, k) without comparing types.
* Given type C, charge max(1, k, bill(A, C)). Return B for matching
  shapes and `TypeMismatch` otherwise.

[The bill](BottomCompare.v) is directional. The first inner error
wins. Public inference needs one plus the final internal cost.
Checking uses [BottomCheck.price and decision](BottomCheck.v),
including the target sort test. Below each threshold the result is
`Decline OutOfFuel`. Runtime can grow even at fixed fuel.

[SpineType.principal](SpineType.v) assumes a well-formed environment,
injectivity and typings of the heads at the given universe arity.
The readback has any proposed type Y iff analysis returns a type
whose translation is definitionally equal to Y. A certificate for
the actual history supplies the premises at arity zero via lookup.
Public inference then succeeds iff fuel suffices and the readback
is well-formed. Checking succeeds iff fuel suffices and the readback
has the requested translated type.

[SpineEqual](SpineEqual.v) predicts `check_defeq` at every fuel for
two independent spines and local programs. It accounts for left
failure, right failure, type mismatch and raw comparison in order.
With a certificate, success means exactly adequate fuel and
`VIsDefEqU` of the readbacks. For two nonempty spines the separate
`raw` theorem needs only the outer lookups.

## Compressing a block

[SpineCompact](SpineCompact.v) stores the innermost input type and
the internal cost and verdict conditional on that input matching.
Composition agrees with concatenation, is associative and has the
empty summary as identity. Every summary q satisfies

    q ∘ (q ∘ q) = q ∘ q

The second copy tests the boundary from output back to input.
Later copies propagate failure or repeat a comparison already paid
for. Replacing two copies by more in any prefix and suffix preserves
all inference and checking responses, admission success for the
corresponding bodies and, under certification, all declarative types.

[SpineSquare](SpineSquare.v) proves two limits after actual admission.

* At fuel 6 a function from ⊥ to ⊥ → ⊥ accepts a variable of type ⊥
  once and fails at every repetition count from two onward.
* Two and three calls to an identity on ⊥ infer the same type at
  fuel 2. Comparing two calls with themselves succeeds at 2.
  Comparing them with three calls times out at 2 and succeeds at 3.

[SpineObserve.equality](SpineObserve.v) fixes the two local programs
and replaces either or both spines by ones with the same respective
summaries. The public equality response changes iff the bounded
`core_alpha_eq` answer changes, both analyses return matching types
A and B with internal costs k and j, and fuel f lies in this interval.

    max(k + 1, j + 1, bill(A, B)) ≤ f < BottomSelfRaw.fee(A, B)

## Declaration histories

[SpineAdmit](SpineAdmit.v) covers definitions, theorems and opaque
declarations with translated headers. Admission returns the prescribed
extension iff the name is fresh and permitted, the source decision
succeeds in the empty context and fuel covers the header floor and
body check. Scope follows from success.

From a certified history [SpineExtend](SpineExtend.v) replaces
freshness and the source decision with certification of the extension.
[SpineRun.replay](SpineRun.v) starts with recognized declaration
blocks. Each step resolves its heads in the preceding syntactic
environment, including earlier steps in the batch.

    realizable initial history and successful check_declarations
      iff the output is the prescribed installation,
          its history is certifiable,
          all new names are permitted,
          and fuel covers the maximum individual price.

## An error invisible to raw observations

For any finite tree B write D = B → B and let id_B be the identity
on B. [SpineTrap](SpineTrap.v) admits three HintOpaque definitions
from the empty environment and proves certification in both versions.

| Name | Action | Original signature | Modified signature |
| --- | --- | --- | --- |
| I | Identity on D | D → D | D → D |
| M | Discard input and return id_B | D → D | B → D |
| O | Discard input and return id_B | D → D | D → D |

For O(M(I(id_B))) define three costs.

    k = bill(D, D)
    m = 5 + left_depth(B)
    r = max(3 + right_depth(B), 1 + k)

[SpineTrapRaw](SpineTrapRaw.v) shows both tables reach id_B and
give unchecked type D from depth fuel 2. Raw equality with id_B
succeeds in both orders from r. [SpineTrapPublic](SpineTrapPublic.v)
shows the query is well-typed only in the original table. Public
equality in either order succeeds there from r and rejects in the
modified table from 1 + max(k, m). Below each threshold the
corresponding test times out.

[SpineTrapWords](SpineTrapWords.v) allows every word over I, M, O
and any identity seed id_C. Count the leading I symbols and the first
following symbol if present. For count h, weak-head reduction needs
depth fuel 1 + min(2, h) and h + 1 normal rounds. The first constant
function erases the rest. With identities alone the seed survives.

[SpineTrapProbe](SpineTrapProbe.v) proves both tables agree at every
fuel in every context on weak-head results, unchecked inference and
raw equality between any two such words, even with different seeds.
[SpineTrapLanguage](SpineTrapLanguage.v) fixes the seed to id_B.
Public comparison against id_B succeeds at some fuel for every word
in the original table and exactly the words omitting M after the
change. Nonempty passing words have internal inference cost k.
For a rejected word this cost is m when M is innermost and
max(k, m) otherwise.

[SpineTrapProfile](SpineTrapProfile.v) proves the same classification
of words for declarative equality under each certificate.
For any word containing M, no predicate invariant under those raw
observations predicts public acceptance on all reachable certifiable
tables. Inspecting bare M lies outside the probes and reveals its
domain directly.

## Independent controls

`node spines.mjs --check` compares a [JavaScript threshold
calculation](spines.mjs) with a fuel-metered interpreter over 26,470
cases and 221,411 fuel rows. The cases include five declaration styles, loose
variables, ill-typed arguments and deep trees. In 10,580 cases raw
comparison predicts true while public comparison predicts a type
mismatch. In 9,522 of these the weak-head model also predicts the
target identity at the largest sampled fuel.

These counts are experimental. `node spines.mjs --emit` generates
68 finite Rocq controls with 438 fuel rows. They run
`check_declarations` at fuel 28 before testing inference, checking,
raw and public equality, and selected weak-head outcomes.

## Verification and scope

The paired [replay](REPLAY.md) has **93 new closed queries**
in 16 modules. Both runs checked 598 project libraries, 765
including dependencies. The kernel summaries include
`Joint.WrappedRunPattern.pat` among inductives relying on indices
not mattering. This is the same dependency as in the parent.

The raw observations in the counterexample use an empty universe
parameter list. Typing and admission here require the documented
form of the history, the found signatures and the arrow syntax.
A successful raw reduction does not supply these hypotheses.

[Word traces](WORDTRACE.md) extend the weak-head result from identity
seeds to arbitrary scoped programs under the three declarations.
General declared bodies and arbitrary reduction policies remain open.
