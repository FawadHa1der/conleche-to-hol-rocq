# All numerical selectors can agree while a symbolic selector fails

`NumericLimit.numerical_limit` proves in Rocq that there exists a
well-formed LeanPort environment E satisfying

    (forall n, at_number E n) /\ ~ collapsed E.

The witness has one constant and two equations. It has a particularly
strong property at zero free level variables. Every legal pair of
expressions is definitionally equal at every legal type, in every
well-formed term context. Yet the selector equation at a single
free level variable fails, even when one may choose its common type.

The result concerns `VEnvWF` in the pinned declarative relation.
It makes no claim of admission by the executable declaration checker,
by Lean, or by the full port. The proof uses the graph operations in
[SPARSE.md](SPARSE.md). The set-theoretic conjecture there has no role.

## One constant, two computations

Promote.v uses `GenericRank.projection` and `projection_type`. Write Pᵥ
and Qᵥ for projections 1 and 0 and Tᵥ for their common type. The level
α is VLParam 0. Starting with the empty environment, the construction
adds a constant with one universe variable, then two equations with
one universe variable each.

    promote.{α} : Tα → T(α+1)
    promote.{α} Pα ≡ P(α+1) : T(α+1)
    promote.{α} Qα ≡ Q(α+1) : T(α+1)

The constant type is a product with a lifted codomain. Each left side
is a `VApp` with operator `VConst c [α]`. The proof checks the signature
in the empty theory and proves `VDefEqWF` for both equations in the
theory with just the constant. After adding the first equation it
transports well-formedness of the second by `VDefEqWF_mono`.
`Promote.wf` certifies the resulting environment. `lookup`, `rules`
and `inventory` specify the full signature and extra equations.

At universe zero, proof irrelevance gives equality of the projections.
For the induction step, compose the first computation in reverse,
congruence of application to the two equal projections, and the
second computation forward. `promote_equal` works at any well-formed
level v given the equality at v. `all_projections` iterates this
step on numerals. Forgetting the type witness gives `all_numbers`.

This example lies outside the class of `SparseFamily.family`.
`outside_family` uses the fact that neither rule is a literal
selector rule, since its left side is an application. The other case
of `family_spectrum` would bound the numerical selectors, contradicting
`all_numbers`. Thus the example respects the earlier classification.

## What numerical agreement alone implies

`Numerical.numerical_exact` applies to **every** well-formed E.
Agreement at all numerical selectors is equivalent to the following
law for every G with `VCtxWF E 0 G`.

    VIsDefEq E 0 G x y T  iff
        Legal E 0 (length G) x
      ∧ Legal E 0 (length G) y
      ∧ Legal E 0 (length G) T.

Here the zero counts free universe variables. G may have arbitrary
term variables. `Legal` checks term scope, level scope, constant
lookup and universe arity, recursively under binders. The companion
`numerical_context` reduces validity of G itself to the legality of
each entry in its preceding context.

For a typable x, its type T belongs to a sort with a closed level u.
Convert that level to its numeral k. The selector at k+3 makes
`below_bottom` applicable to T, so x can be retyped at Prop.
`numerical_legal` extends this reasoning to all legal syntax by
induction, including arbitrary declared constants with the correct
number of level arguments. Conversion and proof irrelevance then
give the displayed equality. The reverse implication tests the law
on the two closed projections at each numeral, using Prop as their
common type.

## A universe interpretation beyond every numeral

Eventual.v uses the graph universes `U 2 i`. Its function `classify`
assigns a level expression either `fixed c` or `growing k`.
The meaning is eventual, along the diagonal where every parameter
receives the same number t. `eventually` supplies a bound N such that
for **all** W and t at least N,

    vlevel_eval (repeat t W) u = value (classify u) t.

The right side is c in the fixed case and k+t in the growing case.
The bound on W ensures all occurring parameters are actually present.

* Zero gives fixed 0 and every parameter gives growing 0.
* Successor increments either a constant or an offset.
* Max of two fixed shapes uses the larger constant. Max of two growing
  shapes uses the larger offset. A mixed max takes the growing shape.
* Imax gives fixed 0 when the right shape is fixed 0. Otherwise it
  uses the same operation as max.

The max proof combines the bounds of both branches. In a mixed max it
also covers the fixed constant, so the growing branch has caught up.
The imax proof requires positive t for a growing right branch, even
if its offset is zero. For two growing branches their separate
eventual bounds both matter. For example max(100, α+1) and α+1 need
not agree at α=1. Level equivalence implies equality of shapes by
`classify_eq`, evaluating both expressions at one sufficiently large
common W and t.

### Level instantiation

Repeated occurrences of a variable under max cannot double its slope.
The operations use successors and maxima. This is why slope zero or
one suffices along the all-t diagonal of the **actual syntax**,
including any expression supplied as a level argument. The proof
makes no claim about arbitrary numerical trajectories such as 2t.

It would be unsound to substitute into an already classified open
expression using only its diagonal shape. For example α and
max(α, 100) have the same shape, yet substituting zero gives different
constants. Substituting zero for β in imax(α, β) also masks an
unbounded α. `NumericLimit.rules_valid` instead uses the inventory
and arity to reduce each rule at the actual singleton list [v].
The level expressions in the instance are then v and its successor.
`Eventual.next_step` applies to this actual v. No general substitution
law on diagonal shapes is assumed.

### Universe closure

The model L assigns U 2 0 to every fixed shape and U 2 (k+3) to a
growing shape of offset k. `Eventual.hierarchy` proves the four
fields of `MarkedSound.Graph.Hierarchy`.

* At a finite successor both codes are empty. At a growing successor
  use `u_sort`.
* Respect for equivalent levels follows from `classify_eq`.
* For a growing codomain the result rank is max of the two ranks, so
  `u_pi` proves formation. For a fixed codomain the product is empty.
  Any output token would require a ty token in a fibre belonging to
  El(U 2 0), impossible by `room_value`. The empty graph belongs at
  every result rank. This covers imax with a fixed positive codomain
  and growing domain, where applying imax to the collapsed numerical
  ranks would give zero instead of the growing rank.
* Proof irrelevance follows from `u_thin` at rank zero.

## Positive observations of the two projections

PromoteGraph.v defines T(S), P(S) and Q(S) at an arbitrary universe
value S. The two projections are

    P(S) = lam S (fun A => lam A (fun x => lam A (fun y => x)))
    Q(S) = lam S (fun A => lam A (fun x => lam A (fun y => y))).

`P_el` and `Q_el` prove membership in El(T(S)) by three applications
of `lam_el`, using continuity under binder extension. At U 2 0,
`finite_projections` excludes every token in either graph. At every
U 2 (k+3), two finite observations distinguish the graphs in both
directions.

    τ  = arr [ty atom] (arr [atom] (arr [] atom))
    τ' = arr [ty atom] (arr [] (arr [atom] atom))

The first finite input is allowed by `high_input`. Its relative
closure contains ty atom, so [atom] is allowed at the next binders.
The closure of [atom] contains atom. The closure of [] is empty.
Thus τ occurs only in P and τ' only in Q by `observes` and `excludes`.
Both exclusions matter because a test for absence could violate
monotonicity.

For an actual v, write S=L(v) and S'=L(v+1). The interpretation K(S,S')
of promote.{v} is `lam (T S) (b S')`, with

    b(S', X)(t) = (X(τ) ∧ P(S')(t)) ∨ (X(τ') ∧ Q(S')(t)).

`b_cont` proves continuity. For a directed union it suffices to take
the stage witnessing the positive input token of the chosen disjunct.
`b_el` proves membership of b(S', X) in El(T(S')) by relative closure
of each projection. Even if both tests succeed, the union is valid.
`K_el` proves the function typing. Typed β gives `K_left` and
`K_right`. At fixed levels both target projections are empty. At
growing levels the two observations produce the required outputs.

## Soundness and the symbolic failure

ConstantGraph.v interprets constants by a function of the name and
list of level arguments. Their values are independent of the term
assignment, giving regularity by `regular_fixed`. The theorem
`ConstantGraph.sound` has separate premises for the universe hierarchy,
signature validity, and validity of every extra equation instance.

In NumericLimit.v, `signature_valid` uses exact lookup and arity.
Only one name and singleton level lists are possible. Two lists of
equivalent actual levels give equal interpretations by `op_congr`.
Membership in the instantiated signature follows from `K_el`.
`rules_valid` reduces the two rule instances and uses the computations
of K. These checks apply in arbitrary contexts.

The free variable α is growing with offset 0, hence its universe
is U 2 3. An untyped equality of its selectors would equate their
values by `ConstantGraph.closed_eq`, independently of the hidden
type. `PQ_apart 0` contradicts this. The theorems `symbolic_fails`
and `incomplete` give failure of that equation and of total collapse.
Finally `only_numerical` classifies every well-formed level v in this
environment. The selector equation holds exactly when `ceiling v`
returns a numeral.

## Safety before and after specialization

[PromoteSort.v](PromoteSort.v) gives a test with no selectors in its
syntax. Take a well-formed level u and an arbitrary typable argument
x. In this environment `(Sort u) x` has a type exactly when u has a
finite ceiling. At those levels it has every proposition as a type.
The proof of impossibility at a free parameter uses a token in the
interpretation of the operator that cannot occur in a value at a product.

[Parametric.v](Parametric.v) uses the raw program

    test u t = ((render (observe t)) (Sort u)) (Sort u)

where t is a closed term of the source untyped lambda calculus.
Here closed concerns term variables. The target may still have one
free *universe* variable α. Before reaching a lambda, compatible
reduction leaves both sort arguments intact. Standardization and
`Compatible.return_rigid` ensure the first returned lambda has the
identity body. Reaching `(Sort u) (Sort u)` is equivalent to weak-head
termination of t, for every finite-run relation between weak-head
and compatible reduction with the specified pattern relation.

[PromotionSafety.v](PromotionSafety.v) instantiates the test at α.
For each closed source t the following facts hold together.

* The generic test inhabits every proposition.
* Substitute **any** well-formed ground universe expression for α.
  Every compatible reduct of the resulting term has every proposition
  type, for any pattern relation.
* Before substitution, some reachable expression has no type exactly
  when t weak-head terminates. Preservation of a chosen proposition
  along all these paths is equivalent to nontermination.

For example `explicit_escape` takes t to be the identity. Its
generic test reaches the untypable self-application by weak-head
reduction. Each ground instance passes the stronger compatible test.
For Scott-coded diagonal inputs, `no_recognizer` excludes a closed
source term recognizing preservation by halting. The scope is this
specific representation, success criterion and family of tests.
This example rules out inferring generic safety from all ground
instances under `VEnvWF` alone.
