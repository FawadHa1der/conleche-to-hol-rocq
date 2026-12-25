# Two selector tests and an executable arrow fragment

[Proof replay](../REPLAY.md) · [The Church pair](../grove/README.md) · [Earlier selector definitions](../../dependent/spectrum/README.md)

The first positive selector rank and total collapse have different
computational consequences. In every positive bounded example below,
all scoped arrow programs have all their requested proposition-tree
types. A sort applied to itself can still be untypable. The public
weak-head machine preserves bottom-arrow targets on this fragment
even as general preservation fails.

## Which histories?

Write S(u) for declarative equality at a common type of the two closed
selectors at universe level u. Start from the two-constructor
proposition and its dependent eliminator `Elim.decl W v` with scoped
motive level v. Let E be its declarative installation from empty.
Take a well-formed F which extends E in the sense of
[SelectorMore.extends](../grove/SelectorMore.v). Each new declaration
has a `VDeclWF` step and satisfies `EquationsOK`. This includes ordinary
definitions and allows the transport theorem to use both an ordering
from E to F and a pullback of judgments from F into E.

[SelectorPull](../grove/SelectorPull.v) uses the erased generic
selector test in the old sparse model. Pulling a derivation back
can introduce extra local variables. The generic test can still
distinguish its two values there. The proof avoids having to find
a sparse interpretation of every new constant. [SelectorMore.suffix](../grove/SelectorMore.v)
therefore preserves the entire original spectrum.

* If `ceiling v = Some n`, S(k) holds exactly through n, and S(u)
  on a scoped level means u is bounded by n.
* If `ceiling v = None`, all the selectors agree and F is collapsed.

Here `ceiling` computes a constant value or detects unboundedness.
This conclusion also holds given the corresponding `stable E F v`
hypotheses directly. It does not classify all well-formed environments.

## Two judgments distinguish all three cases

Put `g = Sort α` with one free universe variable and no term variables.
The first judgment types `(λx : ⊥, x) g` at ⊥. The second asks if `g g`
has any type.

| Motive ceiling | First judgment | Second judgment | S(1) | Total collapse |
|---|---|---|---|---|
| 0 | no | no | no | no |
| positive finite | yes | no | yes | no |
| unbounded | yes | yes | yes | yes |

[SelectorSort.operator](../grove/SelectorSort.v) proves a stronger
rule at any well-formed context. Applying `Sort u` to x is typable
exactly when x is typable and S(u + 3) holds.
[Choice](Choice.v) makes S(1) equivalent to universal typing of labelled
programs over proposition-valued leaves. This allows a separate tree at
every binder, dependent ambient leaves and proof-valued free slots.
The converse pulls a single identity judgment back into an injective
theory, even with an extra local context.

[Trichotomy.middle](Trichotomy.v) exhibits the preservation failure.
The first redex above is typed at bottom. Its reduct g cannot have
that type. In the universal regime the probe, head and parallel
preservation properties each hold exactly at total collapse. The
zero case only needs a vacuous implication for that particular probe.

## Exact program decisions and operational meaning

The following results apply whenever [Cases.regime](Cases.v) holds.
There are two ways to establish it.

* The upper case needs a well-formed F and S(1). In the histories
  above this is `safe_target W v = false`.
* The lower case needs a well-formed F with `Pull F E` into some
  well-formed injective E. This includes certified histories by the
  identity pullback. It imposes no separate injectivity premise on F.

In particular merely assuming the absence of S(1) in an arbitrary
environment is insufficient justification for using the lower proof.

With common bottom leaves and a telescope of arbitrary arrow trees,
[Cases](Cases.v) decides three declarative questions by booleans.
There is no input scoping promise.

| Question | Lower case | Upper case |
|---|---|---|
| Has the requested tree type | synthesis matches its shape | scoped |
| Has some type | synthesis succeeds | scoped |
| Equal at some common type | both synthesize the same shape | both scoped |

[Fixed](Fixed.v) proves that constant maps leave the syntax and
telescope unchanged. It obtains scope from the original judgment
before introducing new variables. [Open](Open.v) proves synthesis
and comparison exact for scoped programs over an arbitrary additional
dependent context. [Under](Under.v) uses these facts to reflect
judgments even if a pullback sends new constants to local variables.

[Machine](Machine.v) connects the tests to the actual LeanPort
readers for the emitted term and target. Under the slot condition,
the conjunction of these successful readings, the declarative typing
judgment and some successful `whnf` call is equivalent to the boolean
test plus weak-head halting of the erased term. Every typed lower
program terminates at some fuel. For **any** scoped divergent program
and requested tree, readable typing together with `OutOfFuel` at
every fuel is equivalent to S(1). `omega_test` is a closed instance.
No rule here identifies readable declarative typing with acceptance
by the executable type checker.

[Preserve](Preserve.v) proves preservation for arbitrary weak-head
reducts and successful executable readback at each requested
bottom-arrow type. In the upper case use scope preservation. In the
lower case reflect source typing, use safe reduction in the injective
theory, then transport source typing forward. This explains why the
generic sort counterexample outside this fragment does not interfere.

## What a program can decide

[Classifier.boundary](Classifier.v) quantifies over any tree T.
An object-language classifier takes a running program q and branches
a and b, all closed and declaratively typed at T. If q succeeds at
some fuel, the classifier application must succeed exactly when a
does. If q never succeeds, it must agree with b. The observation uses
the actual public evaluator in a fixed executable environment.

Such a classifier typed at `T → T → T → T` exists exactly when S(1)
fails, under the regime hypotheses. Below the first rank every typed
q succeeds, and `λq a b. a` works. Where T has no inhabitants the
quantification is vacuous. Above it, even a closed classifier d with
no typing premise fails. Set `r = λx. d (x x) Ω I` in erased syntax.
Then `q = r r` takes one step to `d q Ω I`. The claimed decision would
make it halt exactly when it fails to halt. All three inputs can be
labelled at T. This is an internal direct-input result. It makes no
claim about arbitrary external algorithms or a particular resource bound.

## What public admission supplies

[SelectorPublic](../grove/SelectorPublic.v) and
[SelectorGate](../grove/SelectorGate.v) separate the executable batch,
reading, declarative history and injectivity. For an ordinary
`check_declarations` batch on a certified prefix, the new output is
certifiable iff realizable. It then has only the zero selector rank.
[SelectorReplay](../grove/SelectorReplay.v) proves that successful
reading suffices for structural replay on a replayable prefix.
[SelectorLocal.local_iff](../grove/SelectorLocal.v) reduces certification
to scanning the first `length rs` rows of the result and checking
the local signature or definition against each replayed predecessor.

There is a concrete limit. [SelectorExamples](../grove/SelectorExamples.v)
proves that a metadata-wrapped axiom type and a let-bound opaque body
both pass public admission at fuel 8 from empty, yet the reader and
reconstruction fail. Neither example demonstrates an invalid readable
declaration. Whether every readable accepted batch satisfies the local
typing obligations remains open here.

[Graft.exact](Graft.v) changes the receiving model. After successful
public admission and a scan of the fresh rows, existence of a valid
extension over E is equivalent to disjoint names and local obligations
**in E and its successive extensions**. A collision prevents structural
installation. [Lift.batch](Lift.v) proves that for a realized ordinary
batch admitted from empty, name disjointness alone is necessary and
sufficient. The replayed model extends the original batch model in
the declarative ordering. Both signatures and defining equations are
preserved.

[PairModel](PairModel.v) instantiates this theorem on the nonempty,
two-definition family in Grove. Its names avoid all four eliminator
names. For every positive finite bound there are two histories with
the same scanned ordinary rows. The history from empty is certified.
The second history adds those rows above the declarative recursor.
Both prove the named query equal to I. For the same executable table
and Ω syntax, the lower model excludes readable typed divergence.
The bounded model admits it at every requested tree without total
collapse. The recursor was installed declaratively. Public acceptance
of that recursor is outside this result.

```text
full_port_complete=false
proof_acceptance=false
```
