# Sparse graphs and the strict selector hierarchy

Fix a natural number n. Write S(n) for `at_number E n`. The finite
observations in this model distinguish the next selector equation
S(n+1) while validating S(n). In particular, `minimal_strict` in
SparseSound.v rules out S(n+1) for the empty signature extended by
the selector equation at n. Each additional equation needs its own
interpretation. A uniform upper bound for every possible environment
would be false.

The Rocq development uses predicates on finite tokens and pointwise
equality. The values themselves can be infinite. No large-cardinal
assumption enters this construction. The separate motivation at the
end is an unchecked set-theoretic conjecture.

Under S(3), `simultaneous` in Overlap.v gives a single expression
which is a proposition and has any specified finite collection of
successor ranks. The model therefore assigns a **single value to each
expression under an assignment**, possibly lying in many universes.
The key example is a dependent product with an arbitrarily large
domain and fibres whose decoding has only one possible element.

## Finite observations in SparseGraph.v

Use inductive tokens
`atom | ty t | arr F t`, where F is a finite list of tokens. Values
are predicates on tokens. Inclusion and equality are pointwise. All
finite lists below are used through membership. Define a preorder ≤
on tokens by identity for atom and ty tokens, and

    arr F s ≤ arr G t   iff   s ≤ t and
      for each f in F there is g in G with g ≤ f.

The proof of `below_trans` recurses on a comparison and proves both
directions of composition together. This permits the input comparison
to run in the opposite direction. A value A can act as a type code.

    D(A)     = {s | ty s ∈ A}
    C_A(F)   = {s ∈ D(A) | some f in F satisfies f ≤ s}
    El(A)    = {X ⊆ D(A) | for all s ∈ X and t ∈ D(A), s ≤ t implies t ∈ X}.

Closure is relative to D(A). For X ∈ El(A) the values C_A(F), for
finite F ⊆ X, form a directed family with union X. Each is in El(A).
An empty list supplies the base point. Concatenation supplies upper
bounds. The reversal of order on graph inputs handles η.

Define raw operations without any typing test on the argument of
application.

    t ∈ app(f,X)          iff  some finite F ⊆ X has arr F t ∈ f
    arr F t ∈ lam(A,b)    iff  F ⊆ D(A) and t ∈ b(C_A(F))
    ty(arr F t) ∈ pi(A,B) iff  F ⊆ D(A) and t ∈ D(B(C_A(F))).

The last two sets contain only the indicated token shapes. Functions
b and B come from evaluating a body in an extended assignment. They
are monotone and preserve the directed unions specified by
`continuous` on **all** inputs. The proof uses pointwise order
on assignments, where i indexes a directed family of assignments and
the union assignment has value ∪ᵢρᵢ(k) at variable k. Every required
finite list appears at a common stage by induction on the list. In
the two binder cases C_A(F) for fixed F commutes with directed unions
in A. This gives a directed family of extended assignments. To avoid
universe restrictions one only needs the index type `list token`
with a predicate specifying available indices.

### Typed operations in SparseGraph.v

For the following results the bodies are continuous. The lemma names
are `beta`, `lam_el`, `app_el`, `eta`, `lam_congr` and `pi_congr`.

1. For X ∈ El(A), app(lam(A,b),X) = b(X) by the directed union
   property above. This argument needs validity of X. It does not
   validate untyped β for arbitrary inputs.
2. Suppose b(X) ∈ El(B(X)) on all valid inputs. Then lam(A,b) lies
   in El(pi(A,B)). For upward closure of arr F s along arr G t,
   C_A(F) ⊆ C_A(G) by the input comparison. Use monotonicity of
   b and relative closure at the larger approximation.
3. If f ∈ El(pi(A,B)) and X ∈ El(A), then app(f,X) ∈ El(B(X)).
   A witness F for s gives s ∈ D(B(X)) by monotonicity. If s ≤ t
   and t ∈ D(B(X)), continuity of B yields a finite H ⊆ X with
   t ∈ D(B(C_A(H))). Use G = F ++ H to enlarge the input and
   apply relative closure of f to arr F s ≤ arr G t.
4. For η, let f ∈ El(pi(A,B)) and b(X) = app(f,X). Every arr F t
   in f belongs to lam(A,b) because F ⊆ C_A(F). Conversely, an
   arr F t in this lambda has witness G ⊆ C_A(F) with arr G t ∈ f.
   Hence arr G t ≤ arr F t. By step 3 the latter token lies in
   D(pi(A,B)), so relative closure of f finishes the argument.
5. For equality of two lambda values or two product codes it suffices
   that the domains agree and that the bodies agree on all valid
   inputs. Use pointwise equality throughout, including for D and C.
   Unconditional structural substitution on raw syntax needs only
   congruence of the operations when the bodies agree on every input.

### Universe bound in SparseUniverse.v

Measure depth by d(atom)=0, d(ty t)=1+d(t), and d(arr F t) equal
to the maximum of d(t) and all input depths. This counts type tags.
The inductive predicate `room j t` expresses d(t) ≤ j. The universe
codes in the graph model are

    Uᵢ     = ∅                            if i + 1 < n
    Uᵢ     = {atom}                       if i + 1 = n
    Uₙ     = {ty atom}
    Uₙ₊ⱼ   = {ty t | d(t) ≤ j}           if j > 0.

Then El(Uₙ) contains both ∅ and {atom}, and D(X) is empty for
every X in El(Uᵢ) with i ≤ n. This includes n=0. In particular all
propositions decode to the unique empty value. The universe step
Uᵢ ∈ El(Uᵢ₊₁) uses discreteness of atom and ty tags. The
special case Uᵢ = {atom} keeps the sort immediately below the
boundary distinct from product codes without adding a decoded token.

For A ∈ El(Uᵢ) and B(X) ∈ El(Uⱼ) on valid inputs, the product code
is empty when j ≤ n. Otherwise if ty(arr F t) is in the product,
then ty t occurs in a value of El(Uⱼ), so d(t)+1 ≤ j−n. Every
f ∈ F contributes ty f ∈ A, possible only when i > n, with
d(f)+1 ≤ i−n. This bounds the product by Uₘ for m = max(i,j).
All its tokens are ty-tagged so relative closure holds. The bound
permits arbitrarily many universes, and overlap at low levels.

### Soundness and the selector bound

SparseEval.v interprets an expression by `eval n ls s`, with numerical
level valuation ls and an assignment s of values to de Bruijn indices.
Every constant has empty value, an element of every decoded type.
`eval_cont` supplies continuity of bodies using `eval_sup`.
`eval_shift`, `eval_subst`, `eval_inst` and `eval_levels` handle
lifting and term and universe substitution. These structural results
apply to raw syntax. Typed validity is needed later for β and η.

In SparseSound.v, `Env` implements context membership. For every
valid assignment, `Valid` requires pointwise equality of the two
interpretations and membership of the first in the decoded type.
`El_congr` transports that membership to the second. The theorem
`sparse_sound` proves this invariant by induction on LeanPort
`VIsDefEq` under the explicit premise `valid_rules n E`, which
requires validity of all allowed instances of every extra equation.
`valid_selectors` uses `u_thin` for levels evaluating to at most n.
This justifies the sole extra equation in `minimal_rules`.

The contradiction in `sparse_next` starts with an untyped equality
of the two selectors at n+1. It uses `numeric_erasure` and
`erased_generic` to recover an equality of variables at a generic
type. Interpret that type by Uₙ and the two variables by the values
from `u_split`. Soundness would equate ∅ and {atom}. This avoids
assuming that the hidden type witness in `VIsDefEqU` is the canonical
selector type. Downward closure gives the full bound `sparse_upper`.

### The sharp sort threshold

SparseCast.v assumes well-formedness, S(n), and soundness of the
environment at n, expressed by `interpreted n E`. Then for every
well-formed context and every numeral k the following are equivalent.

* Sort k has type Prop.
* The application of Sort k to itself has some type.
* k + 3 ≤ n.

`sort_number_iff` and `stuck_number_iff` cover every n including 0,
1 and 2. For symbolic k the corresponding criterion is well-formedness
of the level and the same inequality at every numerical valuation.
`sort_application_iff` allows any typable argument. Under that bound
`apply_sort` assigns the application every proposition.

The upper bound needs conversion inversion. A derivation of Sort k
at type T forces a chain of conversions from Sort (k+1) to T up to
equivalent levels. Every edge preserves the graph value by
`cast_eqv`, even if the ranks at successive edges differ. If
n ≤ k+2 then Uₖ₊₁ differs from U₀ by `u_apart` and has a token absent
from every product by `u_marker`. The token is atom at the borderline
n = k+2 and ty atom above it. Thus T can be neither Prop nor a product
in this range. The converse uses `sort_prop` in Fragment.v and
the low-rank conversions of Overlap.v. It does not assume semantic
completeness.

## Symbolic sort conversion

Numerical cutoffs leave a question about levels with parameters.
Two levels may agree whenever they are large while differing at
small values. For instance take α+1 and max(α+1, 2) at n = 4.
Their values differ only at α = 0, where both universe codes are
empty. At all other assignments the levels agree. In SortSpectrum.v,
`single_blind` and `marked_difference` exhibit the lost distinction.
`symbolic_counterexample` rules out assigning Sort α the type
Sort max(α+1, 2) in a two-constructor history with motive level 4.

### Two independently chosen valuations

Marked.v defines M(n,m,i,j) using two numerical valuations of one
level expression. The primary value i selects Uᵢ. At i ≥ n, add
the **bare atom** exactly when the secondary value j equals the
chosen natural number m. Keep the cases i < n unchanged. D ignores
all bare atoms, so the universe decodes to exactly the same set of
tokens. The new bare atom belongs to D(Uᵢ₊₁), and its only comparison
is with itself. This explains why `m_pi` and `m_thin` reuse the
original proofs and `m_sort` needs one new case.

Write shallow(u) for u+2 ≤ n at every valuation. Define link(u,v)
to hold when the levels are equivalent or both shallow.
`marked_exact` shows that equality of the two marked codes for all
m and both valuations is equivalent to link(u,v).

If either level has some primary value at least n, equality of the
two codes forces the other primary value to be at least n as well,
by membership of ty atom. Equality at the bare atom for all m and
all secondary assignments then forces equivalence at every valuation.
If neither level reaches n, `high_or_constant` gives two constants.
The marker for n−1 distinguishes it from every smaller level. The
remaining possibilities are equal numerals and two shallow levels.

### From graph values to LeanPort judgments

MarkedEval.v abstracts the interpretation over the assignment of
sorts and reuses continuity of the graph operations. MarkedSound.v
exposes the four requirements on that assignment in `Graph.Hierarchy`.
It verifies soundness for the marked codes and all instances of a
selector rule bounded by n. In SortSpectrum.v, `detects_markers`
propagates this equality along conversion paths and `detects_history`
transfers it to the indicated two-constructor histories.

SortPath.v gives the converse when S(n) holds. For two shallow
levels and n ≥ 3, `low_path` uses the ceiling dichotomy of Spectrum.v
and the conversions through bottom of Overlap.v. For n < 3 the only
possible pair of shallow levels must be equivalent. Thus for a
well-formed theory with S(n) and `detects E n`, well-formed levels
and valid context, the three tests are exact.

| LeanPort question | Criterion |
| --- | --- |
| Is there a conversion path between Sort u and Sort v? | link(u,v) |
| Does Sort u have type Sort v? | link(u+1,v) |
| Are Sort u and Sort v equal at some common type? | link(u+1,v+1) |

If both sorts have the same type T, `shared_sort_type` gives their
equality at T. The gap between paths and shared types is genuine.
At n = 3, Prop and Sort 1 are connected by a path but have no
common type (`third_gap`). Sorted sort injectivity holds through
n = 3 under detection and fails under S(4). SortSpectrum.v specializes
these results to the histories using `sort_paths`, `sort_types`,
`sort_equalities` and `sort_joint`. Its unbounded motive case uses
total collapse.

## Unchecked set-theoretic motivation

This alternative is conjectural and has no role in the Rocq proofs.
It illustrates how graphs can omit information about a default value.

Assume classical set theory with a countable increasing sequence of
strongly inaccessible cardinals κ₁, κ₂, … for this argument only.
Use sets as values and decode A by El(A) = A ∪ {∅}. Interpret the
sorts by

* Uᵢ = ∅ for i < n,
* Uₙ = {∅, {∅}},
* Uₙ₊ⱼ = V(κⱼ) for positive j, where V is the cumulative hierarchy.

Interpret λ A.b as the graph of x ↦ b(x) on El(A) with all pairs
whose output is ∅ omitted. Apply by unique lookup with default ∅.
On arbitrary malformed sets use ∅ for missing or nonunique outputs.
For Π A.B take the set of all such graphs with values in El(B(x)).
If that set is {∅}, use ∅ as the code. In both cases decoding returns
exactly the graph set, including the empty function graph.

Every decoded type contains ∅. Thus all constants without equations
can have value ∅. Every type in Uᵢ for i ≤ n decodes to {∅}, so all
such products return the empty code regardless of domain size. This
includes the impredicative case of imax. At higher result ranks the
closure of V(κⱼ) under small indexed families, powersets and pairs
is the size argument. Inaccessibility matters because the ranks of a
family indexed by an element of V(κⱼ) must stay bounded below κⱼ.
For the interpretation of raw syntax one can work with arbitrary sets
and replacement. No fixed set of all values is needed.

Sparse lookup gives β and η on elements of the product. Omitting the
default pairs is essential for η of ∅ at products with different
domains. Soundness would follow by induction on equality under related
assignments with actual equality of values. At rank n both projections
agree on all inputs. At rank n+1 apply them to Uₙ, then ∅ and {∅},
to obtain distinct outputs. At n=0 the first clause for Uᵢ is empty.
There are two proposition codes, both decoded as the same singleton,
which still validates proof irrelevance.
