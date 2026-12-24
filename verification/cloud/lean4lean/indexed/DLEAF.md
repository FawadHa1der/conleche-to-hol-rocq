# Dependent predicates, hidden choices and typed arrow programs

**Executable extension.** [The public checker correspondence](ATOM.md)
now covers `infer`, `check` and admission for the ordinary arrow
fragment below, with exact fuel and rejection reasons.

---


Work in the [certified seven-declaration history](BodyChecks.v) at
zero universe parameters. One small language now gives two different
kinds of information about LeanPort. It detects structure through
conversion even when a leaf is a product. It also gives an exact
typing criterion and proves termination for well-typed terms in a fragment of the
[arbitrary arrow-tree translation](MACHINE.md).

## A leaf that uses its binders

For a proposition A, form

    C(A) = Π x : A, Π P : (A → Prop), P x.

The predicate domain A → Prop has a higher universe than A. Yet
C(A) is a proposition, because P x is a proposition.
[DLeafExact.cell_prop](DLeafExact.v) checks the two lookups needed
for P x. In C(B(i)) the two copies of B(i) mention i at indices
one apart. [DLeafSub.beta_body](DLeafSub.v) proves that simultaneous
substitution at arbitrary tree depth supplies the same closed index to
both. P and x remain local.

Put C(B(i)) at every leaf of a [tree motive](SHAPE.md), keeping the
identity minors. The result of [active reduction](DLeafDecl.v) is
still the identity at the major's chosen bit b. The call has some
type iff its written bit c equals b. For a requested identity header
on an independent tree u with bit d, [typing and common-type
equality](DLeafApart.v) both require exactly t = u and c = b = d,
where t is the body's tree. [History validation](DLeafHistoryApart.v)
has the same criterion for an ordinary definition, theorem or opaque
entry at the designated fresh name.

## Recovering a mixed tree

[DLeafAlgebra.free](DLeafAlgebra.v) proves a stronger result. Generate
formulas from B(false), B(true), binary arrows and arbitrarily nested
C. In any well-formed local context, two interpretations are
definitionally equal at some common type iff the formulas are identical.

A product at the root no longer identifies an arrow. To rule out
C(A) converting to X → Y, invert the outer product. Y would have to
convert to Π P : (A → Prop), P x. An atomic Y cannot be a product.
Otherwise the left domain of Y is a proposition. That domain cannot
convert to A → Prop, by uniqueness of typing and sort injectivity.
The contextual [selector separation theorem](TwinSpectrumOpen.v)
recovers the individual leaf bits, even in right branches under binders.

Now let any subset of the atomic positions refer to the computed
index. Keep a literal Boolean at each other position. Write t[b] for
the formula obtained by filling all live positions with b.
[DLeafPattern](DLeafPattern.v) implements this grammar in both syntaxes.

* [Public evaluation](DLeafFamily.v) returns the identity on t[b]
  from fuel 3+j, for major delay j, and declines at every lower fuel.
  The equation holds with arbitrary ambient context and parameters.
* [Declarative typing](DLeafTyping.v) at the header X → X requires
  precisely c = b and t[b] = X. The index test remains necessary
  even for a constant motive. Two well-typed calls are equal at a
  common type iff the two instantiated formulas agree.
* Both possible answers together recover the pattern. One answer can
  hide the difference between a live occurrence and a literal.
  [The scan](DLeafTrace.v) retains the whole pattern, including under
  independently readable continuations.

## Exponentially many histories at one sound endpoint

[DLeafWords](DLeafWords.v) uses the n bits of w to mark positions in
an arrow chain of cells. A 1 selects a live occurrence. A 0 selects
literal false. The final cell is fixed at false. Set the written
index and major to the same bit b. Use the all-false header for all
proposed opaque entries.

| Input b | Output labels before the final cell | Valid scans among 2ⁿ distinct proposals |
|---|---|---:|
| false | n zeros | 2ⁿ |
| true | w | 1 |

All the bodies individually have a type. Both rows use the same
reconstructed sound environment. The exact scan criterion also
survives an independently readable continuation whenever one matching
reference reaches the specified final environment.

[DLeafBalanced](DLeafBalanced.v) removes a size distinction. Replace
each bit by the bit and its complement. Every n-bit word now gives
an executable body with exactly 184n more syntax nodes than the
empty-word body at the same bit and delays. At false, **2ⁿ distinct
scans are all certifiable**, give the same sound endpoint, and
return exactly the same public weak-head result at every fuel. At true,
the answers distinguish every pair of distinct words. These are
proposed-history and evaluation theorems. They do not assert public
admission of every mixed pattern.

## What the ordinary arrow fragment can compute

Assign each source atom i an arbitrary Boolean bit(i), interpreted
by B(bit(i)). Allow a separate finite arrow tree at every lambda
and in every context slot. The source typing rules are
[Arrows.typed](../arrows/Arrows.v), with conversion identifying
exactly the trees that coincide after relabelling atoms by their bits.

[DLeafSimple.exact_type](DLeafSimple.v) proves equivalence with
LeanPort declarative typing at the translated result type. Even the
existence of **any** LeanPort type yields a source typing derivation.
The proof inverts applications, rules out an atomic operator type by
fibre rigidity, and uses product injectivity to recover the argument
type. [DLeafDecide](DLeafDecide.v) computes a principal labelled tree
or failure. Two programs are equal at some common type precisely when
both computations return the same tree. The reverse implication uses
proof irrelevance at that proposition.

[DLeafRealize](DLeafRealize.v) proves weak-head termination by
reducibility on erased terms, including open terms. The variable case
uses neutral heads, and the lambda case uses a simultaneous substitution
lemma under arbitrary binder depth. [DLeafMachine](DLeafMachine.v)
transfers this to public LeanPort evaluation in any global environment
with the program variables in assumption slots. Every successful answer
is the emission of a source term of the same type, and its reading in
the certified environment is a definitionally equal weak-head normal
form. Exhaustion at every fuel excludes any declarative type there.

This concerns the specified pure fragment. It leaves the separate
[conditional universal typing construction](../arrows/README.md)
intact. The new source decision procedure concerns declarative typing,
with no equivalence claimed to executable `infer` or `check_defeq`.

[DLeafEscape](DLeafEscape.v) shows why ordinary source atoms cannot
silently be extended to arbitrary cells. Give a function variable
type C(A) and its argument type A. Their application has type
Π P : (A → Prop), P x, which cannot convert to any formula in the
grammar. A source treating the function's type as a rigid atom
rejects that application outright.
