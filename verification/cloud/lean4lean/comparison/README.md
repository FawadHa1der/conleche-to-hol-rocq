# One equation and one redex

For the [two-branch recursor](../dependent/Elimination.v), two small
tests answer different questions. The first asks what the declaration
adds to the theory. The second asks whether ordinary beta reduction
preserves types. Both apply to **every** scoped motive level v, including
levels with parameters. These are results about the pinned LeanPort
declarative calculus in Rocq. The project flags remain false.

## Replace the declaration

Write E for the result of the declaration in the empty environment and
S(v) for equality of the two Church selectors at Sort v.

* **With signatures.** For any well-formed theory F containing the four
  signatures of E, every declarative equality of E is derivable in F
  exactly when F satisfies S(v). In particular we may replace the two
  iota equations by the single selector equation at its canonical type
  and obtain the same theory. This includes open judgments mentioning
  the recursor. See [inclusion_test and replace_exact](SelectorTheory.v).
* **Without signatures.** For any well-formed F whatsoever, every
  equality of E whose context, endpoints and type are constant-free is
  derivable unchanged in F exactly when F satisfies S(v). No extra
  variables are needed, and intermediate derivations may mention all
  four constants. See [pure_test](Conservative.v).

The [simultaneous interpretation](Interpret.v) commutes with lifting,
term substitution and universe instantiation. Interpret the inductive
proposition by ⊥ → ⊥, both constructors by the identity at ⊥, and the
recursor by a function returning the left branch. Why does that branch
type-check at an arbitrary input? The input and the chosen constructor
are proofs of the same proposition. Congruence of the motive transports
the branch to the requested fibre. Accounting for the **other computation
equation** is where S(v) matters.

Consequently the recursor and the empty signature with just one extra
equation have the same selector spectrum and the same answer to total
collapse. See [same_spectrum and same_collapse](Conservative.v).
This reduces the higher finite-rank problem to the theory `minimal U v`.
It does not solve the problem for ranks two and above.

## Test preservation with one application

Let B = ∀ P : Prop, P and let u be one free universe parameter. Consider

```text
(λ x : B, x) (Sort u)  →  Sort u
```

The raw step works for any pattern rules. Under S(1) the left side has
type B. More generally, if t has **any** type A, wrapping it in this
identity gives a proof of **any** proposition P. The function can be
converted to A → P because that product itself is a proposition.

The right side has type B **exactly when there is total collapse**.
The useful direction is subtle. Given Sort u : B, specialize the level
to zero and to u+1. Proof irrelevance gives Sort (u+1) ≡ Prop at B.
Conversion needs an equality at a sort. Recover a path of conversions
from some sort to B by peeling the typing of Sort u. Traverse that path
backwards with the equality, then convert the canonical typing of Sort u
to Sort u : Prop. The [earlier test](../dependent/collapse/CollapseTest.v)
finishes the proof. See [bottom_sort_test](Escape.v).

[Preservation.v](Preservation.v) proves the following equivalent for E.

1. The displayed redex preserves its type B whenever it has that type.
2. Every empty-pattern weak-head step preserves typing.
3. Every ordinary parallel beta step from a typed term gives a
   declarative equality at its original type.
4. The motive is identically zero or E is totally collapsed.

For the safe case, [SafeBeta.v](SafeBeta.v) uses the four injectivity
fields to recover a valid argument typing at the original lambda domain.
In a collapsed theory a different argument suffices. Substitution
preserves the syntactic conditions checked by Legal. Thus preservation
alone cannot certify that a theory discriminates types.

**At motive rank one** the displayed term is a proof of B whose one-step
reduct fails to have type B. This also rules out a general preservation
claim for any pattern relation containing that beta step. There is no
conflict with [preservation on the translated image](../arrows/Image.v).
The argument Sort u lies outside the image of untyped programs. The
declarative beta rule itself requires a correctly typed argument at
the annotated domain. The counterexample uses **raw** reduction.

## Evidence and replay

Run the [fresh baseline](../bounded/README.md#replay) first. With the same
Rocq version and two new destinations, run from this directory

```sh
python3 -B check.py /path/to/bounded-build /path/to/comparison-build
python3 -B replay_preservation.py /path/to/bounded-build /path/to/preservation-build
```

The second run includes all three modules of the first. Each copies
the completed baseline, checks the base sources, compiles its additions
and recursively checks the combined target list. The result records
object hashes and the complete kernel summary. These are incremental
runs. The [three-module record](../../evidence/lean4lean-comparison-v1/)
and [six-module record](../../evidence/lean4lean-preservation-v1/)
overlap. The preserved checker log is gzip compressed.

For an offline integrity check run
`python3 -B review.py --lean-root /path/to/leanport`. This checks the base
archive, matches the sources, queries and driver digests, compares
the shared object digests and parses both kernel logs. The compiled
objects themselves are transient. A fresh replay is required to check
the proofs again. The six-module run covered 125 project libraries
(289 with dependencies) and 503 named queries including the base.
The kernel reported no axioms, type-in-type, unsafe fixpoints or
assumed positivity. Its separate category for inductives relying on
indices not mattering lists Corelib's eq_true and eq, and Stdlib's eq_dep.
