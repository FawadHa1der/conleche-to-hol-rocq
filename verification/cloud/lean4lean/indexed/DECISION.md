# A lambda program can choose the next program

In the seven-action [LeanPort history](BodyChecks.v), give a dual recursor
a **program** as its major. Run the program until it produces a weak head.
If the answer is a bare L or R, run the corresponding subtree. If the
answer is a lambda or an applied constructor, leave the entire call in
place. An infinite guard prevents either branch from running.

[DecisionTree](DecisionTree.v) makes this precise for arbitrary finite
decision trees. Each terminal menu may itself contain [static choices](SWITCH.md)
using Direct, the dual recursor and a transparent alias. Its leaves are
open lambda programs with arbitrary finite arrow trees on their binders.
A singleton menu suffices for an ordinary program leaf. Dynamic nodes
use the dual recursor directly. They do not pay for Direct or the alias.

## Why this handles arbitrary guards

Write the guard as a labelled term scoped at two. Free index 0 means L
and free index 1 means R. To test a closed Church program, apply it to
those slots. Inside binders, [DecisionPaint](DecisionPaint.v) preserves
locally bound variables. It translates a binder's annotation with
`ArrowReader.etch`, shifting the leaf assignment as usual. Guard slots
do not capture variables in annotations. The total implementation maps
all higher free indices to R, but the validity hypothesis excludes them.

`paint_sub` and `paint_beta` give the substitution law. `test_image`
gives both directions for the entire raw head-beta path. A constructor
slot is inert, so translation cannot manufacture a lambda redex.
`test_normal` relates the endpoint to weak-head normality after
forgetting the labels. This argument works even before imposing
typing or context conditions.

## Public and active normalization

Assume a valid tree at depth d, a readable assignment for the labels,
and d local assumption slots. The executable environment is `BodyChecks.ds`.
The following three propositions are equivalent.

1. The inductive source predicate `terminates` holds. At a menu this
   means weak-head halting of the erased chosen program. At a dynamic
   node the guard must halt. A hit additionally requires termination
   of exactly its selected child. A miss finishes at this node.
2. Public `whnf` accepts the compiled term for some fuel. If the
   source does not terminate, **every** fuel declines with `OutOfFuel`.
3. The reading of the whole term has an active weak-head normal form
   for [JointPatterns.rules](JointPatterns.v) in LeanPort's semantic
   reduction relation.

The first equivalence is [DecisionTree.halts](DecisionTree.v).
[DecisionActive.active](DecisionActive.v) gives the second. The difficult
direction starts at the active normal form. Determinism and the finite
path give accessibility of the input. Every step of a demanded major
lifts to the whole call, so accessibility descends to that major.
Induction then recovers a finite guard computation. A hit leaves a
shorter decision tree, and a miss needs no child hypothesis. No
decidability assumption about halting is used.

## Exact fuel and output

[DecisionCost](DecisionCost.v) groups head-beta steps into the batches
used by `core_beta`. After the batches a lambda or bare constructor takes
one unit. An applied constructor takes two. A callback costing `1 + m`
runs under one predecessor of the caller's fuel. A selected child starts
under two predecessors. Hence the two demands overlap.

| Guard result | Least fuel for the node | Public result |
|---|---|---|
| Bare tag, selected child costs n | 2 + max(m, n) | Child result |
| Lambda or applied tag | 2 + m | Original call |
| Divergence, or selection of a divergent child | No finite fuel | OutOfFuel |

A [trace](DecisionTrace.v) stores the least fuel and two syntax results.
`value` characterizes success at **each fuel**. `active_value` characterizes
each semantic normal form. On a miss the public checker keeps the original
guard. The active endpoint uses the normalized guard in that same call.
The proof of `projection` constructs the precise one-major repair, including
when the miss is buried behind earlier successful decisions.

[DecisionExamples](DecisionExamples.v) checks a Church selector padded
by n identities. Its two adjacent binders contract in a single batch.
Both choices have public threshold `3 + n` even with Ω in the unused
child. Putting Ω in the guard itself prevents termination for all
children. For `(λx.x) (λx.x)` as the guard and two looping children,
fuel three returns the original call. Its reading differs from the
one with the guard reduced to `λx.x`. Thus equality of the returned
reading with an active normal form needs an additional hypothesis.

## Scope and experiments

[Typing](DECISION-TYPING.md) supplies such a hypothesis. This compiler
fixes the written index of every dynamic node to the left projection.
That permits both raw choices and imposes an extra obligation on typing.
[Computed indices](SYNC.md) remove this restriction for one enclosing
gate with independently computed programs.

Run `node indexed/decision.mjs --check` from the lean4lean directory.
The source evaluator takes individual beta steps. The second machine
substitutes whole binder batches and uses explicit callback budgets.
For terms of sizes one through nine, scoped at two, with one deterministic
annotation scheme, 28,544 guards gave 1,420 hits, 27,123 misses and one
cycle. The experiment checked 85,669 trees across 475,602 tree/fuel pairs.
15,757 trees required different public and active results. A repeated
source term detects an exact cycle. Hitting the separate step bound would
fail the experiment. The finite model uses singleton menus with closed
leaves. It does not execute LeanPort.

The Rocq theorems concern this compiler image and this history. They
leave general termination, public inference, declaration admission and
the full port open. The [replay guide](REPLAY.md) records the kernel
checks and remaining audit conditions.
