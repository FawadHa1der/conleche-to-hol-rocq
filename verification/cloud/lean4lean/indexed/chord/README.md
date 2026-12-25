# A 34-node policy separation

Two ordinary, independent definitions pass LeanPort admission, and
the fixed query typechecks, all at fuel 2. Normal weak-head evaluation
exhausts its rounds at **every depth**. Eager evaluation returns the
identity exactly from depth 17 onward. The query needs 262,146 rounds.
[Classify.witness](Classify.v) and [Execute](Execute.v) establish this
for the pinned LeanPort model in Rocq.

## Construction

Let B denote the common bottom leaf, b = B → B and I = λx:B.x.
For any A, write Nᵣ[A] for the Church numeral λh:(A → A).λy:A.hʳ y.
In each application a numeral is instantiated at the appropriate
simple arrow type. Let U = b → b and V = U → U. Install in order

```text
D x y = y                      D : b → U
C f   = (((N₂[V] N₃[U]) N₄[b]) f) I
                               C : U → b
query = C (D I)
```

Only the outer body changes across the family. Neither definition
mentions any global name. Both rows use the original public
declaration interface. The syntax of C contains two lambdas per
numeral. It uses the arrow hierarchy to repeat an operator, which
in turn repeats its argument. The elementary identity 4^(3²) = 262,144
explains the number of calls to D. One round first opens C and a
last round returns the local identity.

[Triple.linear](Triple.v) counts variables, lambdas and applications
in the body of C. It excludes the surrounding binder, type annotations,
the inner row and the query. This convention gives 34 nodes. The
[preceding doubling family](../weave/README.md) gave a 140-node
witness. The new size result has an explicit grammar restriction.

## Complete classification for left-associated triples

Replace 2, 3 and 4 by i, j and k. For i, j ≥ 0 and k ≥ 1, define
s(j,0) = 1 and s(j,i+1) = 1 + j·s(j,i). Then

| Quantity | Exact value |
|---|---|
| Outer body nodes | 2(i + j + k) + 16 |
| Least common fuel for installation and checking the identity query | 2 |
| Rounds | k^(j^i) + 2 |
| Depth when enough rounds are available | 4 + s(j,i) |

[Execute.method](Execute.v) gives the result for each mode, any
depth, local context, universe parameter list and raw payload p
in C (D p). The result is I when both bounds fit and `Decline OutOfFuel`
otherwise. [Triple.exact](Triple.v) specifically checks p = I.
The evaluator discards p before forcing it. No inference about
the admissibility of arbitrary raw replacements follows.

With **each numeral at least 2**, [Classify.exact](Classify.v)
proves the following list exhaustive for normal failure at every
depth together with eager success at some depth.

| i | j | k | Number of triples | Least eager depth |
|---|---|---|---|---|
| 2 | 2 | 18 through 31 | 14 | 11 |
| 2 | 3 | 4 | 1 | 17 |
| 3 | 2 | 5 | 1 | 19 |

[Rank](Rank.v) converts the two caps to binary arithmetic. Since
k ≥ 2, an exponent of 20 already exceeds the eager cap. Bounding
j^i leaves only four possible exponents below 20. Monotonicity and
the endpoint tests decide each window. [Classify.minimum](Classify.v)
proves the least separating size is 34, attained only by (2,3,4)
in this grammar. Other grammars remain open.

## Why the first descent is enough

The main invariant [Action.acts](Action.v) is quantified over
**every pending operand**. Give an operation two numbers h and w.
For any operand y, h local beta batches expose the first occurrence
of f, applied to a residual z. After that call, starting with z in
the opened D body has the same round-by-round result as starting
with y with w − 1 rounds removed, provided the depth covers the
first descent. Saturating subtraction makes this statement include
early timeout. This quantification lets a pending operand contain
more occurrences of f.

* [NumeralStep](NumeralStep.v) proves the exact beta batch with
  an arbitrary remaining application spine.
* [Action.advance](Action.v) removes w rounds for a whole operation
  by joining its initial exposure with its residual. Repetition adds
  those round costs without increasing the necessary depth.
* [Growth.scales](Growth.v) expresses the effect of an operator
  as (h,w) ↦ (d + h,m·w). A numeral acting on it gives a new
  operator with parameters (1 + n·d,mⁿ). Iterating this recurrence
  yields the geometric sum and the exponent in the table.
* [Execute.rounds](Execute.v) joins this invariant to the original
  two-row dispatch. It keeps the first descent as a necessary
  depth test and proves that later descents fit the same budget.

## Double-exponential rounds

In [Higher](Higher.v), replace the three-numeral operator by
n iterations of N₂[U] acting on N₂[b]. The body has 8n + 12 nodes
and still checks at fuel 2. Exact rounds become 2^(2^n) + 2 and
depth becomes 2^(n+1) + 2. Both modes fit the rounds iff n ≤ 4.
At n = 5 a 52-node body requires 4,294,967,298 rounds in the
uncapped recurrence. The earlier JavaScript run observed only
a prefix. The proof is by induction and binary comparison.

## Next experiment beyond triples

Run `node indexed/chord/trees.mjs` from `verification/cloud/lean4lean`.
The independent [enumerator](trees.mjs) uses a numeral-level stack
machine. Expand an atomic numeral with both operands at once, and
allow any remaining spine. It enumerates this broader syntax through
34 nodes, with the same final I and each r ≥ 2.

```text
Q ::= Nᵣ | (Q Q)
X ::= f  | (Q X)
C f = X I
```

Of 185 bodies, 177 reached I and eight exceeded the eager cap. The
only separating body observed was the same triple. In every observed
prefix the first descent attained the maximum depth. This is finite
evidence. The script neither checks admission nor proves the grammar
complete. The original [syntax experiment](../weave/check.mjs) uses
a different representation with explicit lambdas and substitution.

Next prove a uniform lower bound for this wider grammar. Every
numeral adds at least eight nodes including its attaching application,
so four require at least 36. For one to three numerals classify
all parenthesizations and the possible splits into blocks above f.
Test the equations value(P Q) = value(Q)^value(P) on numeral trees
and uses(P X) = value(P)·uses(X) on inputs. The formula for cost
to the next named head still needs a proof for arbitrary trees.
Keep the first-descent bound explicit. A later peak would falsify
the depth argument even if the total number of calls is correct.

[Replay instructions](../REPLAY.md) document the evidence. The
results concern a common-bottom fragment in LeanPort. General
admission invariants, arbitrary dependent operand behavior, the
selector collapse problem, S(1) and the 195-target audit remain open.
Keep `full_port_complete=false` and `proof_acceptance=false`.
