# When the public checker agrees with source typing

For the ordinary arrow programs in [the dependent-leaf work](DLEAF.md),
a calculation on the source now predicts the **first decisive fuel and
exact result** of LeanPort `infer` and `check`. It also decides admission
of closed bodies at the designated fresh name. This connects the
[arbitrary-arrow translation](MACHINE.md) to both the executable checker
and declarative typing on the same fragment.

## Scope

Choose any assignment of a Boolean to each natural-number atom. Use
the seven declarations [BodyChecks.ds](BodyChecks.v), no universe
parameters and a list G of assumption slots. Each slot and each lambda
binder may use its own finite binary arrow tree. Translate an atom i
to B(bit(i)) and a fork to a nondependent product. Translate source
variables, lambdas and applications by [ArrowReader.emit](ArrowReader.v).
The fresh declaration uses a separate translated tree as header.

[AtomView](AtomView.v) shows that these type expressions remain fixed
under lifting and substitution. Source atoms with different numbers
can give the same type. [AtomCompare.agrees](AtomCompare.v) recovers
exactly equality after labelling. [AtomCost.source](AtomCost.v)
identifies the result of the new predictor with
[DLeafDecide.synth](DLeafDecide.v) after discarding fuel and the
specific error.

## Why the threshold is computable

Let C(A,B) be the cost of comparing the two painted trees as types,
A on the left. R is rightmost edge depth.

| A | B | C(A,B) |
|---|---|---:|
| Atom | Atom | 1 on matching bits, 7 otherwise |
| Atom | Product | 3 |
| Product | Atom | 2 + R(A) |
| Product | Product | 1 if the bounded alpha test succeeds |

In the remaining product case add one to the comparison cost of
the domains. If they agree, use the maximum of domain and codomain
costs before adding one. The checker gives each child a fresh alpha
test. [AtomMiss](AtomMiss.v) proves the asymmetric costs. In
particular the proposition test examines the universe of the
left product even though there is no way for it to equal the atom.

[AtomInfer.public](AtomInfer.v) gives the following calculation in
**public fuel units**. The source implementation stores one less.

* A variable costs one. It returns its slot type or `LooseBoundVariable`.
* A lambda takes the maximum of two and the body's cost under the
  additional assumption. On success return the arrow from the
  binder type to the body type.
* In an application, infer the function first. Its failure ends the
  test. If it has atomic type, return `ExpectedPi` at the maximum of
  three and the function cost, even if the argument has a loose
  variable.
* For a function of type A → B, include two and the argument
  inference cost in the maximum. An argument error propagates.
  Otherwise let X be its type. Include 1+C(A,X) and return B on
  agreement or `TypeMismatch` on disagreement.

The checker recurses structurally inside `infer_step`. Adding one
for every term constructor would overcharge long lambda chains.
Every lower fuel declines with `OutOfFuel`.

[AtomCheck](AtomCheck.v) adds a header H. Include two for the header
sort. If inference succeeds with X, also include C(X,H), and require
agreement. Otherwise use the inference error. Notice the order of
the comparison. At an application the expected domain is on the
left. For the final check the inferred type is on the left.

## Connection to histories

[AtomBridge](AtomBridge.v) supplies three exact equivalences.

1. `inference` gives acceptance at some result type iff fuel
   suffices and the declarative reading has some type. `checking`
   gives acceptance at H iff fuel suffices and the reading has
   that type. These equivalences take a certified reading of `ds`
   and its decomposition into declaration chunks.
2. For any closed scoped program, `histories` equates validation
   and certification of the proposed history separately with the
   source typing test. No premise asserts that the program passes.
3. `admission` characterizes the full successful return, including
   the exact output environment. The body must be closed and
   scoped. Safe definitions with any hints and safe opaque entries
   use the check threshold. A theorem also requires fuel at least
   R(H) for the preliminary proposition check.
   [AtomAdmit.public](AtomAdmit.v) covers rejection and exhaustion.

For example the application of the identity at B(false) to itself
reduces immediately and fails the argument check. The identity
at B(false) → B(false) applied to the first identity succeeds.
The ordinary typed fragment has [weak-head termination](DLeafMachine.v).
These results leave the separate [conditional universal typing
criterion](../arrows/README.md) in place. They do not establish a
collapsing admitted environment or arbitrary dependent annotations.

## Equality of two programs

[AtomEquality](AtomEquality.v) now characterizes public `check_defeq`.
Let I(t) be the first decisive inference fuel computed above. If the
first program t infers type A, let H be the maximum edge depth of A.
Use this sufficient fuel for a comparison with u.

    max(I(t), I(u), 3+H)

If the first program fails inference, omit the last term. At or above
the bound the checked comparison accepts iff the two declarative
readings are equal at some common type. At every fuel a successful
comparison implies that declarative judgment. This covers open terms
in the same typed assumption context. It includes comparisons in
which either program fails source typing.

[AtomProof](AtomProof.v) proves a separate inference result with
argument checks disabled. It requires an actual source typing
derivation. Ordinary well-typed programs preserve their painted
types even under this internal mode. [AtomCongruence](AtomCongruence.v)
then proves the 3+H bound for raw conversion at a common type.

* When both terms are lambdas and the alpha shortcut fails, compare
  their domains first. Equal labels give syntactically identical
  executable domains. The two pushed contexts therefore coincide,
  even when the source atoms had different numbers. Recur at the
  common codomain, which has strictly smaller height.
* Otherwise the shortcut can finish immediately or the checker can
  use proof irrelevance. The common type is a proposition.
  Its universe check needs at most the right depth, and its own
  reflexive comparison needs at most one plus the height.

The bound may overestimate individual comparisons. A reflexive
alpha comparison can skip all the binder descent. The exact cost
below proves the worst case is sharp at every height.

### First decisive fuel for equality

[AtomDecision.public](AtomDecision.v) predicts the entire answer on
**any** pair of ordinary programs in this context. Every visited
stage starts with the same public fuel. Take the maximum cost of
the stages actually visited.

1. Infer t. Stop on error. Otherwise call its type A.
2. Infer u. Stop on error. Otherwise call its type B.
3. Include C(A,B). Stop with `TypeMismatch` if the labelled trees
   disagree.
4. Include P(t,u,A), the following raw comparison cost, and accept.

For every fuel strictly below the maximum the answer is
`Decline OutOfFuel`. At or above it the answer is always the same
acceptance or the specified rejection. [AtomSharp.criterion](AtomSharp.v)
gives the exact conjunction of sufficient fuel and declarative
equality at a common type in a certified reading of `ds`.

For example let G have two slots, one at an atom and one at a
right comb of depth 12. Comparing the first to the second rejects at
three. In reverse it first rejects at 14. A different example separates
the earlier acceptance equivalence from a guaranteed verdict.
For two slots at atoms of opposite labels, the earlier bound is
three in either order but the checker declines until seven.

### How the raw cost works

[AtomRaw.public](AtomRaw.v) requires a common type A. There are
three cases in [AtomPrice.price](AtomPrice.v), in order.

* A successful 256-node alpha test costs one.
* For two lambdas with common type X → Y and bodies v and w,
  charge 1 + max(C(X,X), P(v,w,Y)).
* In every other case charge 1 + max(2, R(A), C(A,A)).

The final case invokes proof irrelevance. The two-unit minimum
inside the maximum matters even for an atomic proposition. At the
last recursive layer unchecked inference either reads a type or
exhausts fuel. Even on a successful read the sort computation for
the painted type exhausts fuel. With two or more inner units
[AtomProof](AtomProof.v) supplies the exact type and sort. What
remains is the universe test against zero and reflexive comparison
of the common type. No fallback normalization of program bodies
is needed. This argument uses the typed fragment. The malformed
reflexivity control below shows why public inference still matters.

[AtomTight](AtomTight.v) compares distinct variables in the two
outer slots under d lambdas. Every assumption and domain has the
same atom. The variables remain distinct as both de Bruijn indices
increase. Soundness of the alpha shortcut excludes success at
every level, even beyond its budget. Each lambda costs one more
than its body. The final distinct slots require three.
[AtomSharp.all_fuel](AtomSharp.v) proves the public threshold
is **d+3 for every d** and every labelling. The first inferred type
has height d. This realizes the previous upper bound exactly.

## Independent controls

[atom.mjs](atom.mjs) compares a metered evaluator with a separate
unmetered source traversal on 16,384 open terms with repetitions.
There were 868 successes and 1,808 loose-variable, 4,888 non-product
and 8,820 mismatch results. The generator also emits 121 direct
controls. The first 78 cover 24 selected terms and include 30
admissions. Each control
checks the fuel just below the predicted threshold, the threshold
and three units above. It compares the inferred expression on
success and the status of the other operations. The generated file
imports none of the Atom proofs. Both installations passed all 363
calls, including the 24-to-25 fork alpha boundary. These finite
computations are outside the [recursive archive counts](REPLAY.md).

For d from zero through 40, put two distinct assumption variables
of type B(false) under d identical lambdas. Each pair timed out at
d+2 and succeeded at d+3 and d+6. Finally compare the ill-typed
self-application of the identity with itself. Raw `defeq` accepts
at one. The checked call times out at three and rejects with
`TypeMismatch` at four.

[price.mjs](price.mjs) separately compares the exact formula
with fuel-by-fuel execution in JavaScript. Its 20,868 ordered
cases, including repetitions, gave 2,099 acceptances, 4,862
loose variables, 3,441 non-products and 10,466 mismatches.
There were 141,631 checked and 12,284 raw fuel comparisons.
Reversal changed the threshold or the first error in 4,033 cases.
The raw upper bound was attained 254 times. These counts concern
the sample only.

Both installations also compiled 49 generated Rocq controls,
each with three direct calls. They include 255- and 257-node
lambda terms, unequal slot types, applications and early errors.
The routine direct run uses right depth 15 for the long
proof-irrelevance probe. Use `--emit --deep` to include depth
29 as in the JavaScript run. Universes on that probe cause
[exponential branching](ShapeLevel.v) even when fuel is linear.

Run from `verification/cloud/lean4lean` using a fresh scratch
directory and the reviewed padding tree.

```sh
node indexed/atom.mjs --check
node indexed/atom.mjs --emit > "$SCRATCH/AtomControl.v"
rocq compile -q -Q "$WORK/padding/LeanPort" LeanPort \
  -Q "$WORK/padding/Joint" Joint "$SCRATCH/AtomControl.v"
node indexed/price.mjs --check
node indexed/price.mjs --emit > "$SCRATCH/PriceControl.v"
rocq compile -q -Q "$WORK/padding/LeanPort" LeanPort \
  -Q "$WORK/padding/Joint" Joint "$SCRATCH/PriceControl.v"
```
