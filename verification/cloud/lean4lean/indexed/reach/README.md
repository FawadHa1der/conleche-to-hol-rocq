# When the checker rebuilds a variable

**Starting from empty, the public checker can accept a readable declaration
that has no well-formed declarative history.** The starting table for the
ordinary step is itself generated, readable and declaratively well formed.
Both a bad type and a bad body can get through. The distinction is visible
before any declaration is stored.

This is a comparison of the [pinned LeanPort checker][checker] with its
[declarative rules][typing] and this project's [history reader](../PrefixMatchRead.v).
It makes no claim that the production Lean kernel accepts an invalid proof.
The declarative rules record constructor computation and function eta.
The checker can also reconstruct a structure from its fields.

| Precondition before ordinary admission | What is known |
|---|---|
| Certified, arbitrary table | [FibreCheck](../fibrecheck/README.md) gives a counterexample. That table is unreachable. |
| Reachable and declaratively well formed | [Gap.counterexample](Gap.v) gives a counterexample generated from empty. |
| Reachable **and** certified | Open. [Gate.criterion](Gate.v) reduces this case exactly to two expression checks. |
| Every reachable well-formed history can be certified, and every readable accepted ordinary batch preserves such certificates | Impossible by [Gap.incompatible](Gap.v). |

Here *reachable* permits any successful sequence of the two public APIs,
at any fuels, starting from empty. *Readable* means the scanner decodes
the concrete rows. *Realizable* means the decoded declarations have a
`VEnvDeclsWF` derivation. *Certified* additionally requires the exact
`DefEqInjectivity` record for the resulting environment.

[A controlled replay experiment](../cancel/Public.v) changes only the
opaque body, using a [derived replacement](../cancel/Repair.v). Both
calls pass at the same fuel. The repaired history is realizable and the
original one is not, yet they have the same reconstructed environment.
The interactive [comparison](https://fawadha1der.github.io/conleche-to-hol-rocq/discoveries/#histories)
shows which information each stage retains.

## A two-call example

1. [Probe.generated](Probe.v) uses `admit_inductive` at fuel 8. The family
   has one constructor, one field and no index. Its entire generated
   rule and signature pass the scanner. [Positive.history](Positive.v)
   proves the corresponding declaration well formed.
2. [Probe.accepted](Probe.v) uses `check_declarations` at fuel 12 for
   one opaque value. [Read.decoded](Read.v) verifies both the fresh row
   alone and the full table. Replay reconstructs all signatures and
   equations. [Separate.impossible](Separate.v) refutes the required
   typing judgment. [Gap.permanent](Gap.v) shows that no later sequence
   of successful calls to either API can repair that full history.

In mathematical notation the generated fragment is

```text
Prop = Sort 0
B    : Sort 1
C    : Prop → B
F.{u} : Π (M : B → Sort u), (Π p : Prop, M (C p)) → Π b : B, M b

F M f (C p) = f p
```

Use the recursor to ask for a type and always return the same answer
on constructors.

```text
D b = F.{4} (λ _ : B, Sort 3) (λ _ : Prop, Sort 2) b

submitted value     λ b : B, Sort 1
inferred type       Π b : B, Sort 2
submitted type      Π b : B, D b
```

For a constructor, the equation directly justifies the computation.
For a variable, the checker constructs `C (proj₀ b)` internally and
then uses the same equation. The minor ignores the field, so the
projection disappears. **None of the submitted expressions contains
a projection.** [Focus.inputs](Focus.v) checks the typing of both
comparisons. The public `check_defeq` accepts both. The same file
rules out any declarative equality between their endpoints, even
allowing the common type of the equality to be chosen freely.

## What the rules really imply

[Retract](Retract.v) defines a projection using only the recursor.

```text
get b     = F.{1} (λ _ : B, Prop) (λ p : Prop, p) b
rebuild b = C (get b)
```

The term-level operation here is named `wrap` in the proof to distinguish
it from environment replay. Rocq verifies the following facts at zero
universe parameters, in any well-formed term context.

* `get (C p) = p` for every well-typed field.
* `rebuild (rebuild b) = rebuild b` for every well-typed major.
* `b = rebuild b` at B **if and only if** there is a well-typed field p
  with `b = C p` at B.
* That equality suffices to derive `D b = Sort 2`.

The missing step is visible on the generic variable. In the context
`b : B`, **no** field expression p makes b definitionally equal to C p.
The checker also accepts the closed comparison between the identity
function and the rebuilding function. The declarative equality fails
there as well. This gives a test of the structure eta rule independent
of the example using higher sorts.

### How to prove a judgment impossible

[Switch](Switch.v) supplies a graph interpretation with a marker. A
constructor always produces the marker. The type B also permits an empty
element. The eliminator returns the branch result when marked and the
empty graph otherwise. [Separate](Separate.v) validates the entire
signature and the polymorphic computation rule, including dependent
motives, in this interpretation. At the empty input, the proposed value
exhibits an observation its declared result type cannot contain.

Two other tests narrow down the consequences.

* [Header](Header.v) submits an axiom with type
  `Π b : B, Π z : D b, z`. A derivation would force the type of z
  to convert to one fixed sort. Two valid assignments to b give
  different observations. [Infer](Infer.v) checks the exact returned
  universe and rules out any typing at its translation.
* [Erasure](Erasure.v) submits the true statement `Π P : Prop, P → P`.
  A discarded argument contains the bad header. Inference returns the
  intended type, and weak-head reduction returns the ordinary identity
  proof. The stored expression has **no type**. Submitting the reduced
  proof instead gives a realizable history. This distinguishes failure
  to validate the stored derivation from proving a false proposition.
  The discarded-argument example also covers opaque values and safe
  definitions with arbitrary reducibility hints.

## Which parts of the checker are covered?

[Boundary.cut](Boundary.v) proves a successful scan consumes exactly
one generated inductive block, even when callers may submit mutual
families. The motive and minor counts fix the block boundary.
[Unfold.delta](Unfold.v) finds the recorded equation for every successful
bare delta step after reachable replay. [Spine.delta_spine](Spine.v)
extends the result to applications at any depth. Given a well-formed
environment and context, a typed readable input keeps its original type
and is definitionally equal to the translated output. No injectivity
assumption is used. This addresses the hidden-definition issue from
FibreCheck for generated histories.

[Oracle](Oracle.v) imports [LeanPort.InferSoundness][oracle] unchanged.
Every successful read translates, and correspondence plus environment
well-formedness gives `KernelEnvSyntacticBridge`. The generated example
satisfies that bridge. At fuel 12, each of the three fields of
`MethodsSound` fails separately. Above, the open computation refutes
`WhnfSound`. The two closed function types refute `DefEqTypesSound` for
both ordinary and eager conversion. Thus `CheckerMethodsSound` fails.
The pinned conditional theorem `infer_sound` remains valid.

[OracleStep.one_at](OracleStep.v) proves admission conditional on the
predecessor's concrete method contracts at the row's fuel and its
predecessor, for the row's own universe parameters. [Batch.batch](Batch.v)
iterates that result, using the actual reconstructed predecessor of
each row. There is no need to assume well-formedness of each intermediate
table. [Batch.certified_batch](Batch.v) preserves certificates under
the same contracts. These contracts are sufficient and are stronger
than the exact tests below.

## What would settle the certified case?

> **Later result.** [Cancel](../cancel/README.md) proves dependent product
> cancellation, closed canonicity and the exact two-variable form of
> the remaining test. The discussion below records the Reach checkpoint.


[Batch.exact](Batch.v) reduces all readable ordinary batches over
reachable certified histories to one row. [Gate.criterion](Gate.v)
eliminates proposed names and installation too. For every such
predecessor, two implications in the empty context are necessary and
sufficient. Both use unique universe parameters and readable expressions.

1. When inference of the proposed header succeeds and its inferred
   type reduces to a sort, the translated header must form a type.
2. Under that same executable header check, if the checker accepts
   a body at the header, the translated body must have that type.

[Gate.both_fail](Gate.v) refutes both implications for the generated
predecessor above. [Gap.exact_premise](Gap.v) shows **exactly** what
is missing to use it as a certified counterexample. It suffices to
prove `DefEqInjectivity Positive.model`. If the certified preservation
law holds, the model must instead fail injectivity.

[Pull](Pull.v) interprets B as Prop, C as identity and the eliminator
as projection of its minor. The interpretation validates the dependent
computation rule by beta conversion. It proves sort injectivity, sort
versus product disjointness, noncollapse, the exact selector spectrum
and conservativity on constant-free endpoints. Two obligations remain
by `Pull.remaining`.

* `SortedPiCancellation` recovers equality of domains and dependent
  codomains from product equality at a sort.
* `constant_bottom_faithful` cancels the same unused lambda binder of
  type `Π X : Sort u, X` from an equality of closed terms.

[Collapse](Collapse.v) proves the open comparison, the closed product
comparison and the proposed value typing **all hold after translation**
to empty. Their failure before translation rules out unrestricted
reflection by this map. A candidate proof of cancellation must distinguish
a neutral B from a constructor, or establish precisely the restricted
reflection it uses. Start with [Retract.compute](Retract.v) for arbitrary
dependent motives and [Switch.iota](Switch.v) for the model test.

## Reproduce

Sources through `3e69c170a` on `research/dependent-observers`. The
[archive](../../../evidence/lean4lean-reach-v1.json.xz) extends the
[unchanged FibreCheck record](../../../evidence/lean4lean-fibrecheck-v1.json.xz).
It includes hashes, compiler output, eight expanding recursive checks
and two recursive checks on the clean build. The first build reused
226 verified parent objects. The second built all 247 files from source
on the same host with Rocq 9.2 and OCaml 5.4.1. All object hashes matched.
Both final checks covered 412 libraries, including 245 project libraries.
Two older FibreCheck modules were built but lie outside that closure.
All 173 Reach queries and eight additional queries in the pinned
InferSoundness module reported closed. No axioms, type-in-type, unsafe
(co)fixpoints or assumed positivity were reported.

Run from `verification/cloud/lean4lean`. The first command checks
archived evidence and local project sources. The second also checks
the [LeanPort checkout][lean]. The last one recompiles in a new
directory with up to four concurrent workers, then runs recursive
`rocq check -o -bytecode-compiler yes` with no admitted libraries.
Use an unused path for `NEW_DIR`.

```sh
python3 -B indexed/reach/replay.py
python3 -B indexed/reach/replay.py --lean-root "$LEAN_ROOT"
source ../activate-linux.sh
python3 -B indexed/reach/replay.py --lean-root "$LEAN_ROOT" --build "$NEW_DIR" --jobs 4
```

This research replay leaves `full_port_complete=false` and
`proof_acceptance=false`. The paused 195-target audit is separate.

[lean]: https://github.com/FawadHa1der/lean4lean-to-rocq-hol/tree/5aaf5789ca978a823f2bca76d8882281b61cdf79
[checker]: https://github.com/FawadHa1der/lean4lean-to-rocq-hol/blob/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq/Checker.v#L537-L603
[typing]: https://github.com/FawadHa1der/lean4lean-to-rocq-hol/blob/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq/DeclarativeTyping.v#L93-L156
[oracle]: https://github.com/FawadHa1der/lean4lean-to-rocq-hol/blob/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq/InferSoundness.v#L292-L335
