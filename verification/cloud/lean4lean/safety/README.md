# When can a proof lose every type?

Fix the [two-constructor history at motive rank one](../bounded/README.md).
Write B for ∀ P : Prop, P. Its declarative theory equates all propositions
while retaining a distinction between sorts and products.

Given **any closed untyped lambda program** t, there is a computable
constant-free term C(t) with no free variables or universe parameters.
It has every proposition as a type. Starting at C(t), these are equivalent.

1. The source t reaches weak-head normal form.
2. A raw reduction path reaches `Prop Prop`.
3. A raw reduction path reaches a term with no type whatsoever.

This holds for weak-head reduction, for full parallel beta reduction
and for every relation on finite runs containing the former and
contained in the latter. Any pattern relation is allowed. The observation
in (2) and (3) is existential reachability. There is no fairness assumption
or guarantee that every possible strategy will terminate.

[Strategy.v](Strategy.v) proves more in `run_cases`. Every reachable
expression is either still equal to C(t) at **every** proposition and
can take a weak-head step, or is exactly `Prop Prop`, a weak-head normal
form with no type. Uniform preservation at any one proposition is
equivalent to source nontermination. For instance C(I) and C(Ω) are
declaratively equal even though the former can lose all its types and
the latter preserves every proposition along all such runs.

The result concerns the pinned LeanPort declarative calculus and its
raw relations, checked in Rocq. Its premise is a declarative environment
history. Whether an executable kernel would admit that declaration is
a separate question. Both project acceptance flags remain false.

## How the two constructions work

[Stuck.v](Stuck.v) first exposes the local problem.

```text
D = λ x : B, x x
D Prop  →  Prop Prop
```

D can be used at the function type Sort 1 → B, which is itself a
proposition. Thus the input type checks. If the result had any type,
inverting application would give Prop a product type. Peel the conversions
from its typing. Universe uniqueness allows the conversion path to be
compressed to a single sorted equality. That would equate a sort and a
product, contradicting the rank-one separation theorem.

The [call-by-name observer](Observe.v) translates t to a program O(t)
which returns exactly the identity I when t terminates. It passes the
rest of the computation as a function, so it can discard any final
closure. A source contraction induces a **nonempty** sequence in the
observer. Determinism and accessibility of terminating runs give the
converse. Write O below for its [bottom-annotated rendering](../arrows/Reduction.v).

```text
instrument t = O (D Prop)
check_run t  = O Prop Prop
```

* In the first construction, weak-head evaluation waits for O before
  entering the argument. [Guard.v](Guard.v) works with an arbitrary
  argument. [Halting.v](Halting.v) gives the exact failure test. Full
  reduction can contract D Prop in the argument immediately, even
  when O diverges. See `early_failure` in [Compatible.v](Compatible.v).
* The second construction C(t) uses two inert arguments. The inner
  application has any proposition as its type, including Sort 1 → B.
  For the reverse direction, if **any** parallel path first exposes
  a lambda in operator position, unconditional pure beta standardization
  gives a weak-head path to a lambda. This forces the source to halt.
  The weak-head lambda is I, whose body is an irreducible variable.
  Even a path reducing inside that body must therefore retain it.
  This is `return_rigid`. Until the identity is applied, the expression
  has the form of a rendered program followed by two copies of Prop.
  Its only other possible form is `Prop Prop`.

## What the diagonal argument rules out

[Scott.v](Scott.v) gives an injective closed syntax encoding with checked
case analysis. The diagonal problem K(p) asks whether p terminates on
the Scott code of p. Ordinary closed weak-head termination and K reduce
to each other. For one direction apply p to its own code. For the other
use a closed program that ignores its argument.

In [DiagonalSafety.v](DiagonalSafety.v) the input to the classifier
is the **Scott code of the source index p**. The target is fixed to
C(p applied to the code of p). No closed untyped lambda term receiving
that input can correctly select between two branches according to
failure reachability, even if only termination of the selected branch
is observed. The same holds for preservation. Even a recognizer that
halts exactly on the preserving inputs would have to halt on its own
code exactly when it does not halt on its own code.

This is a source-language nondefinability theorem and an explicit
reduction. The proof does not include a universal Turing machine,
a compiler from arbitrary external algorithms, or a translation from
Scott data to a separately fixed encoding of raw Lean syntax.

## Exact costs and independent experiment

For a terminating t let n count weak-head contractions and s count
pending arguments down its initial left application spine. The checked
equations for the number m of weak-head contractions to `Prop Prop` are

| Construction | Equation | Theorem |
|---|---|---|
| First | m + 3s = 7n + 3 | [instrument_exact](Cost.v) |
| Second | m + 3s = 7n + 2 | [check_exact](CompatibleCost.v) |

Both directions are checked for every pattern relation. These measure
weak-head contractions alone. The initial spine is precompiled into
continuation frames, saving three contractions per frame.

Run `node experiment.mjs` for the [independent finite experiment](experiment.mjs).
With Node 24.22.3 the closure machine and substitution tests covered
ten fixtures and 41,272 closed programs of at most eleven nodes. Both
costs agreed on 41,267 halts. Three programs repeated an exact state and
two hit a limit. A cutoff is inconclusive. The experiment tests raw
execution and does not check declarative typings. The [independent
Rocq classification](SMALL.md) resolves both cutoffs and proves
exact coverage and counts. The first divergent input outside this
syntactic test has twelve nodes.

## Reproduce the proofs

Use the [baseline](../bounded/README.md#replay) and
[comparison replay](../comparison/README.md#evidence-and-replay) with
Rocq 9.3.1 and Stdlib 9.2.0. From this folder, using a new destination,
run

```sh
python3 -B check.py /path/to/preservation-build /path/to/new-build \
  Stuck Observe Guard Halting Compatible Strategy Scott DiagonalSafety Cost CompatibleCost \
  --lean-root /path/to/leanport
python3 -B review.py ../../evidence/lean4lean-safety-v1 --lean-root /path/to/leanport
```

The first command verifies the inputs, compiles new modules, checks
assumptions and runs the recursive kernel checker. It archives compressed
logs under the new build's evidence folder. The second checks historical
integrity offline. It does not execute the prover.

The [four-module archive](../../evidence/lean4lean-halting-v1/) is a subset
of the [ten-module run](../../evidence/lean4lean-safety-v1/). The latter
covers 135 project libraries, 299 with dependencies, and 590 named
assumption queries including the baseline. No axioms, type-in-type,
unsafe fixpoints or assumed positivity were reported. The separate
indices category lists eq, eq_true and eq_dep as in the baseline.
`full_port_complete=false` and `proof_acceptance=false`.
