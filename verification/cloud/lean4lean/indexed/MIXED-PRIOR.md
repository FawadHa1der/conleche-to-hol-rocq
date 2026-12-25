# Do these named calls preserve universal computation?

[MixedProbe.run](MixedProbe.v) takes an old LeanPort environment, raw
requests, a list of **names** in application order and admission fuel.
It computes a result without being given the old dictionary, a common
arrow domain, a graph, call indices or any particular lambda program.

| Result | Exact meaning |
|---|---|
| None | No mixed grammar covers the requests and the call, or public admission fails at this fuel |
| Some (out,true) | Public admission produces out and wrapped weak-head success is equivalent to source weak-head halting |
| Some (out,false) | Admission produces out but the wrapper makes success constant on closed programs |

The domain of the last two rows also includes the grammar condition.
For any function assigning arbitrary finite bottom-painted arrow trees
to the binders of each closed program while preserving erasure,
[MixedProbe.exact](MixedProbe.v) proves the equivalence for the
actual nested applications of the supplied names. The same answer
works for all such assignments. [MixedProbe.specification](MixedProbe.v)
also characterizes true by separation of identity and Ω. See
[the three cases](NEUTRAL.md) for the Scott obstruction, exact
returned expressions and failure thresholds.

The test concerns raw weak-head success at some evaluation fuel.
It does not establish a typing judgment for an arbitrary program.
Admission fuel is a separate input. The [typed bridge](NeutralBridge.v)
still needs chunking, prior certification and a successful local
call check. The [arbitrary typing theorem](../arrows/Universal.v)
still assumes the selector equality in a well-formed environment.

## Discovery with assumptions

A selected declaration has the common type A → A, with a finite
arrow tree for A. It is a monomorphic assumption or a forwarding
definition whose body applies earlier names to the argument.
Old hits use the real first-match order. The surrounding table can
contain malformed or unrelated entries. Public admission checks
chronology and collisions, including with unselected old names.

[MixedShape.iff_project](MixedShape.v) reduces the mixed grammar
to distinct names and the existing forwarding grammar on two
syntactic projections. Only during discovery, a bodyless assumption
gets an empty forwarding body. Both the domain and the original
codomain survive, so a bad header cannot turn into a valid one.
[MixedOld.find](MixedOld.v) preserves first-hit lookup under this
map. [MixedNew.titles](MixedNew.v) preserves every title, even on a
malformed request. Invalid axiom requests without a suitable product
are given a non-lambda body that fails the forwarding grammar.

1. [MixedHint](MixedHint.v) recovers the normalized domain from the
   last request. With no requests, the first target supplies it.
   With neither, the empty dictionary and leaf zero suffice.
2. [MixedPrune](MixedPrune.v) grows the readable prior by the
   [bounded sweep](SLICE.md). It scans backwards from the union of
   old references in request bodies and query targets, excluding
   new titles. All syntax dependencies count, including those hidden
   beneath an assumption.
3. [MixedFast](MixedFast.v) runs the actual mixed reader with the
   unmodified old table and requests. It decodes the target word in
   the returned dictionary. Its exactness theorem quantifies over
   **all** possible prior names and domains. Its fuel theorem recovers
   the sharp threshold and fixes the entire answer from there on.
4. [MixedPath.graph and mandatory](MixedPath.v) prove that selected
   prior names are precisely those reachable in the original table
   from those roots and precisely those required by every witness.
   Their order need not be unique.

For example let q be an old assumption and p forward to q. Add
one new assumption r. Calling just r requires no selected old
names. Calling r on p applied to the local argument requires both
q and p, even though evaluation immediately stops at r. The inferred
prior is [q,p] and the positions of [r,p] are [2,1].

## Limits checked on the public interface

[MixedCases](MixedCases.v) checks the example above at a non-leaf
domain. It also verifies a genuine difference between the two tables.
With q and r assumptions and p forwarding to q, the call p(r(q(x)))
returns q(r(q(x))) at fuel three. Running the projected table instead
returns x. The projection is solely for syntactic discovery.

For r(z(x)) with z absent, admission of r succeeds. Raw evaluation
returns r(z(x)) but the call check rejects the unknown constant.
Installing a well-typed eta expansion for z repairs the call check.
The result still falls outside the forwarding grammar because z has
a nested lambda body. [MixedCases.outside](MixedCases.v) proves that
**no** alternative choice of dictionary or domain repairs this gap.
[The independent head analysis](head/README.md) explains how to
handle arbitrary ignored suffixes when only raw behavior matters.

## Independent experiments

Run `node mixed-prior.mjs` here. The finite model uses two domain
labels and checks row syntax, name availability and chronology.
It does not execute LeanPort. It compared 3,600,384 batches with
115,212,288 ordered dictionary and domain tests. All 271,084
successes had a realized least dictionary. In 6,572 cases more
than one minimum order worked. A single sweep lost 6,550 successes.

A separate pass with nonempty named words compared 286,720 cases
against 9,175,040 order and domain choices and direct head expansion.
Of 23,078 successes, 8,172 needed more old names than the batch alone
and 1,132 recovered the second domain with no new requests. Of
18,423 stopped calls, 7,516 retained a suffix after the blocker.
Running the projection erased the blocker in every stopped case.
