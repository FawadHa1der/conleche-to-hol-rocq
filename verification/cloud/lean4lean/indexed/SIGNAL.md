# What all closed universe judgments miss

Take the **same** small lambda expression, with one free universe variable.

    ⊥ = Π P : Prop, P
    e = (λ x : ⊥, x) (Sort u)

LeanPort's public `whnf` returns `Sort u` at every fuel of at least
two, in every executable environment. Below two it declines for lack of
fuel. Public `infer` in the empty environment at fuel ten rejects the
input with a type mismatch.

Now consider [a declarative family](Signal.v) parameterized by a Boolean
formula in conjunctive normal form (CNF). Every instance types e at ⊥.
**The returned expression has type ⊥ exactly when the formula is
satisfiable.** The formula occurs only in the universe levels of one
recursor. It appears nowhere in e or its requested type.

For the same number of Boolean variables, all these environments agree on
every well-formed context and typed equality with zero free universe
parameters. This includes open term variables, dependent products,
the recursor itself, and every finite numeral. The agreement persists
after adding common recursors to the block under the conditions below.
Consequently even all those observations together cannot predict
preservation of this typing.

These are the declarative judgments and executable functions of the
[pinned LeanPort source](https://github.com/FawadHa1der/lean4lean-to-rocq-hol/tree/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq).
The block has a `VEnvDeclsWF` history, admits every labelled arrow-tree
program in the sense of [LabelledProgram](LabelledProgram.v), and fails
`DefEqInjectivity`. There is no claim of executable admission of this
block. The evaluator above can run with an entirely separate environment.

## How to hide a formula from numerical cuts

For d Boolean variables, use 2d + 2 *universe* parameters.

* The first is a signal s.
* Each variable gets a positive slot p and a negative slot n.
* The last is a new independent parameter t.

Use the input I and nested clause expression G from
[SharedCNF](SharedCNF.v). I takes the maximum of zero, all literal
slots and a penalty `imax(imax(s,p),n)` per variable. The penalty
includes the signal if both polarities are active. Each clause guard
is the maximum of its literal slots, or zero for the empty clause.
G starts with s and applies `imax` with each guard, processing the
clauses from right to left. The recursor levels are

    u = max(t, I)
    v = max(t + 1, G).

They have successor depths zero and one. Together they use exactly
`7 + 10d + 2(c + l)` level constructors for c clauses and l literal
occurrences, with a parameter index treated as a node label.

At every numerical cut b set t = b and all other coordinates to zero.
Then u = b and v ≥ b + 1. This unconditional crossing forces
[numerical collapse](../next/Numerical.v). Symbolic collapse also
requires escape, which here means v > u + 1.

* If escape holds, the `t + 1` branch cannot explain it. Thus G > I.
  Every clause must have an active literal and no pair can have both
  polarities active. Reading positive slots as truth values gives a
  satisfying assignment.
* For a satisfying assignment, set s = 3, t = 0 and give each literal
  slot its truth value. Then I ≤ 1 and G ≥ 3, which suffices.

[Signal.escape_exact and symbolic](Signal.v) prove these directions.
[Signal.contextual_test](Signal.v) gives a further classification.
For two scoped formulas at the same d, agreement on all selector
equations under common recursor additions holds exactly when both
formulas have the same satisfiability status. See the definitions in
[SharedContext](SharedContext.v). Another single-recursor construction
in [GUARDS.md](GUARDS.md) concentrates the satisfiability test at cut
one instead.

## Why arbitrary closed tests cannot separate the blocks

[SignalClosed](SignalClosed.v) first proves a general implication.
When two numerically collapsed blocks have the same recursor names
and arities, legality transfers by induction on expressions. Legality
of a constant only checks lookup, the universe arguments and their
count. This includes the case of different recursor types.
Context validity reduces to legality of successive declarations.
Consequently for every context G we have

    VCtxWF E 0 G  ↔  VCtxWF F 0 G

and, in each such valid context, for every x, y and T,

    VIsDefEq E 0 G x y T  ↔  VIsDefEq F 0 G x y T.

This includes typing by taking x = y. In `closed_contextual` the same
list of new recursors is prepended to both lists, retaining the old
input levels and common arity function. Both enlarged blocks must be
valid. The numerical crossings remain available. This operation is
specific to adding recursors inside one inductive declaration. Later
arbitrary declarations are outside its scope.

[SignalProbe.separate](SignalProbe.v) takes d = 0. The empty CNF is
true and the CNF containing a single empty clause is false. Both models
have two universe slots. They agree on all judgments above but only the
first types the public output at ⊥. Theorems `public_iff` and
`preservation_tests` give the general criterion for this output,
head subject reduction, parallel soundness and sorted product
cancellation. Satisfiability suffices for those last three properties
through total collapse. Injectivity still fails.

## A test independent of this construction

[SignalSort.unbounded_test](SignalSort.v) works in **every** well-formed
declarative environment E. If v is well scoped in U and unbounded over
valuations, then

    VHasType E U [] (VSort v) (VSort VLZero)  ↔  collapsed E.

Here is the forward argument. Substitute an arbitrary well-formed list
of levels and weaken into any valid local context. The typing of the
sort supplies a path of conversions from its usual successor sort to
Prop by [sort_path](../next/SortPath.v). Transport any type at that
successor to Prop. Proof irrelevance now equates its inhabitants.
This holds at every instance, and the successor level is unbounded.
[unbounded_erases_all](../dependent/collapse/Unbounded.v) yields full collapse.
The proof needs no product injectivity or prior numerical collapse.

With numerical collapse assumed, bounded levels pass automatically at
Prop and at ⊥. The tests coincide by conversion between propositions.
Thus in the formula models `every_level` classifies **all** well-scoped
levels at ⊥. Constant levels always pass. Each unbounded level tests
satisfiability. A syntactic occurrence of a free parameter is insufficient,
as `imax(u,0)` is identically zero.

## Sharp finite search bounds

For input and output successor depths i and j, escape means
`u(x) + j < v(x)`. [EscapeCap.optimal](EscapeCap.v) determines the least
uniform inclusive coordinate cap that retains an escaping valuation
of the declared arity whenever escape is possible.

| Arity | Least cap | Reason |
|---|---:|---|
| 0 | 0 | A constant output cannot exceed its depth |
| 1 | i + j + 1 | One fixed test at this value suffices |
| At least 2 | i + j + 2 | The general bound is attained |

For a single parameter x, on positive inputs each level is either
constant at most its depth, or at least x. Also it is always bounded
above by x plus its depth. An escaping pair therefore has constant
input on positive values and output at least x. Test only x = i + j + 1.
The pair `i, max(j,x)` attains that bound.

With two parameters x,y take `u = i + y` and
`v = max(j,imax(x,y))`. Escape forces y ≥ 1 and x ≥ i + j + 2.
The pair x = i + j + 2, y = 1 works. Extra parameters may be ignored.
The upper bound uses the existing [guard construction](GUARDS.md).
Coordinate size and the number of candidate valuations are separate
questions.

## Independent finite check

Run `node indexed/signal.mjs --check` from the lean4lean directory.
[The experiment](signal.mjs) evaluates all 65,536 sets of clauses over
two variables at each point of the six-dimensional grids with inclusive
caps 0 through 3. All crossed every cut from zero through their cap.
At cap two only the empty CNF escaped. At cap three exactly 12,160
formulas escaped, matching a separate truth table. The maximum observed
output minus input was one for 53,376 sets, two for 12,159 and three
for the empty CNF. Those histograms are finite experiments.

For assumption and kernel evidence see [REPLAY.md](REPLAY.md).
Both `full_port_complete=false` and `proof_acceptance=false` remain in force.
