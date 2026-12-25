# What two checked definitions can do

For one fixed query, a 140-node outer body makes LeanPort's normal
weak-head evaluation fail at **every** depth. Eager reduction returns
the identity at depth 20. Both declarations and the query pass public
checking together at depth 2. [Cutoff.split](Cutoff.v) proves the
separation. It arises even with simple types, two independent
definitions, and no literal call to either name in either body.

The two policies cap the number of rounds at 100,000 and 1,000,000
respectively. Each round has its own depth budget. A failure here
returns `Decline OutOfFuel`. It gives no proof of divergence.
These results concern the pinned LeanPort definitions in Rocq.
See [replay and controls](../REPLAY.md) for evidence and scope.

## A small doubling program

Use B for the common bottom leaf, b for B → B, I for λx:B.x and
δ for λh:(b → b).λy:b.h(h y). Define

```text
D x y       = y
P₀ f        = f
Pₙ₊₁ f      = δ (Pₙ f)
Cₙ f        = (Pₙ f) I
query       = Cₙ (D I)
```

P is syntax built into C. Only C and D are installed. The actual
query expression has the same names and the same argument at every n.
Each expansion of D consumes one round, including when the next call
was hidden in an operand of a previous call.

| Quantity | Exact value | Proof |
|---|---|---|
| Nodes in the outer body, excluding its enclosing binder and type annotations | 4 + 8n | [Square.linear](Square.v) |
| Least common admission and query-checking fuel | 2 | [Square.exact](Square.v) |
| Rounds required, including the last local result | 2ⁿ + 2 | [Walk.rounds](Walk.v) |
| Depth required when rounds suffice | n + 3 | [Walk.method](Walk.v) |
| Least local depth for the inlined query | 2ⁿ⁺¹ + 1 | [SquareCost.inline](SquareCost.v) |
| Least local depth after contracting both definitions | 2ⁿ⁺¹ | [SquareCost.contract](SquareCost.v) |

The last two rows use [Compute.exact](../least/Compute.v).
The contracted term is exactly the earlier [doubling example](../least/DoubleRun.v).
At n = 17 the named program needs 131,074 rounds. Its local inlining
needs depth 262,145. [Cutoff.exact](Cutoff.v) proves that normal
reduction succeeds iff n ≤ 16 and depth ≥ n + 3. Eager reduction
succeeds iff n ≤ 19 and depth ≥ n + 3. These cutoffs apply to this
family. No global minimum size of a distinguishing program is claimed.

The proof keeps the actual argument expressions. After n local
batches the outer computation reaches f applied to an unevaluated
tail. Substituting a named application for f preserves these batches.
[Stretch](Stretch.v) exposes the next D within the same round as
the local beta steps. [Walk.tail](Walk.v) proves by induction that
the remaining operand represents exactly 2ⁿ − 1 further expansions
before the supplied continuation. This proves the cost without
executing hundreds of thousands of rounds in a proof script.

A simpler [linear family](Iter.v) uses C f = fᵏ⁺¹ I. It checks at
2 and requires k + 3 rounds at depth 3. [Repeat](Repeat.v) and
[Gap](Gap.v) give the all-fuel laws and policy split. The doubling
family compresses the uses of f. Both refute any round bound based
solely on the number of installed rows and the length of the query.

## Composition changes the halting test

Now fix C f = f I. Compare D x = λy:b.x and D′ x = λy:b.I.
Each inner definition by itself returns a lambda for every closed
replacement. C cannot distinguish them when the only probe is I.
Yet C (D p) observes weak-head halting of p exactly and C (D′ p)
always succeeds at sufficient depth. [Witness](Witness.v) proves
the exact costs including the delayed body ((λy:b.f) I) I.

| Common query on I | Public check | First successful WHNF depth |
|---|---|---|
| Plain C, either inner definition | 2 | 3 |
| Delayed C, either inner definition | 2 | 4 |

[Outcomes.opposed](Outcomes.v) proves opposite results for the
[Scott branch contract](../peel/Diagonal.v). No closed
candidate satisfies it in the reflecting case. Every closed candidate
satisfies it in the constant case, where the two branch observations
agree. The raw replacements can be arbitrary closed lambda programs,
including Ω. Only the declarations and the specific typed probe have
been checked for admission in this comparison. The reflecting
theorem does not require arbitrary raw replacements to typecheck.

### What generalizes

* [Series.public](Series.v) characterizes admission from empty for
  finite tables of independent unary arrow definitions with the common
  bottom interpretation. Names must be distinct and nonreserved,
  bodies must typecheck against their headers, and the fuel must cover
  the maximum row bill. Certification and realizability have separate
  equivalences. [SeriesCert.composed](SeriesCert.v) proves declarative
  equality for any type-compatible route through a certified table,
  including skips and repeats. The public checker theorem additionally
  accounts for the query charge.
* [Dispatch](Dispatch.v) handles the first two rounds with arbitrary
  typed outer bodies and preserves later successful extensions. Its
  decision handles both a returned lambda and a neutral spine. In the
  latter case all pending operands receive the substitution, including
  further occurrences of the parameter. This is an exact residual
  computation. General classification still requires solving it.
* For an outer body that reduces with its parameter free to f applied
  to **closed** operands, let k count the initial batches and let L be
  the local cost of the inner application fed those operands. The two
  installed definitions need max(k + 3, L). Their inlining needs
  k + 1 + L. [Price.savings](Price.v) proves the difference is
  min(k + 1, L − 2). [Price.preserves](Price.v) recovers a typed
  result and definitional equality in the original certificate.
  A literal lambda in place of the pending application can fuse with
  the last batch. [Witness.fusion](Witness.v) gives a typed
  counterexample to the broader price formula, 3 instead of 4.
* [ChainRun](ChainRun.v) handles an arbitrary inner definition with
  any number m of outer definitions whose bodies are literal frames
  f applied to closed operand lists. Feed the lists from innermost to
  outermost, preserving order within each list. The exact gate is
  m + 2 rounds and, when m is positive, at least 3 depth. The residual
  receives the full depth. [ChainEdge](ChainEdge.v) crosses the cap
  with repeated uses of one installed identity while carrying an
  operand. [SeriesCost](SeriesCost.v) joins admission, checking,
  exact output, readback and preservation for matching frame tables.

[Outcomes](Outcomes.v) and [Transfer](Transfer.v) resolve both closed
operand cases. Evaluate the open inner body with the accumulated
operands using [Least](../least/README.md).

| Round gate | Open result | Reflects raw halting | Scott candidates |
|---|---|---|---|
| Fits | Bare parameter | Yes | None |
| Fits | Parameter applied to j ≥ 1 arguments | No | None |
| Fits | Lambda | No | All |
| Exceeded | Any | No | All |

In the applied-parameter case j unused lambdas around a replacement
recover universal weak-head computation. In the overflow case every
replacement fails. Both constant outcomes make the Scott contract
vacuous. The equivalence between reflection and the two probes
Ω failing and λy.Ω succeeding also survives overflow.

## Independent experiment and subsequent proofs

**Update.** [Chord](../chord/README.md) now proves both the
higher-order recurrence and the three-numeral prediction below.
These paragraphs document the experiments that preceded the proofs.

Run `node indexed/weave/check.mjs` from `verification/cloud/lean4lean`.
The [JavaScript evaluator](check.mjs) uses binder symbols, simultaneous
substitution and an operand stack. It expands actual syntax and counts
beta batches and delta rounds. Its tests cover the swapped projections,
operand order, repeated uses, fusion and doubling through n = 20.
The first run exhausted an experimental 2.2 million step cap at n = 20.
A 3.2 million cap completed the sweep and reproduced the two cutoffs.
The script has no declaration checker and contributes no proof evidence.

**Initial conjecture.** Use a second squarer H h f = h (h f) one type higher.
Replace Pₙ f by (Hⁿ δ) f. Finite runs at n = 0 through 4 measured
4, 6, 18, 258 and 65,538 rounds with depths 4, 6, 10, 18 and 34.
At n = 5 the 300,000-step exploratory cap stopped the run at round
88,121 with peak depth 66. Neither termination nor total cost follows
from this prefix. The predicted costs were 2^(2^n) + 2 rounds and
2^(n+1) + 2 depth. A useful induction should track an operator's
action on **arbitrary pending tails** and its maximum cost to the
next name. Prove the higher squarer composes this action twice.
The previous [SquareCost](SquareCost.v) proof tracks local batches,
and [Walk](Walk.v) tracks the number of intervening named calls.

### A smaller experimental witness

Write Nₐ for the Church numeral a, with each numeral instantiated at
the appropriate simple type. Try C f = ((Nₐ Nᵦ N𝚌) f) I with a, b,
c at least 2 and the same D as in the doubling program. The working
hypotheses are

* c^(b^a) + 2 rounds
* 4 + ∑ (b^j) depth, summing from j = 0 through a
* 2(a + b + c) + 16 outer body nodes

The first batch replaces the action of Nₐ by a iterations of the
action of Nᵦ. On the first descent to f this suggests a tree with
b^j applications at level j and b^a leaves, each acting by N𝚌.
Later descents start in subtrees. Prove the bound on later descents
as well as the first cost. Each named occurrence refreshes depth.

| a, b, c | Syntax nodes | Measured rounds | Peak depth |
|---|---|---|---|
| 2, 3, 3 | 32 | 19,685 | 17 |
| 2, 4, 2 | 32 | 65,538 | 25 |
| 2, 3, 4 | 34 | 262,146 | 17 |
| 3, 2, 5 | 36 | 390,627 | 19 |

Under the rounds hypothesis, a finite BigInt search found 16 triples
between the caps. It skips b^a over 19 since c ≥ 2. The unique smallest
body in that search is (2, 3, 4). The evaluator independently counted
the four rows above. This is an experimental lead restricted to this
grammar. [Classify.witness and minimum](../chord/Classify.v) now establish the
34-node result and minimality in this three-numeral grammar.

This work leaves the general dependent-operand classifier, hostile
ambient admission invariants, the broader selector collapse question,
S(1) and the 195-target audit open. Keep `full_port_complete=false`
and `proof_acceptance=false`.
