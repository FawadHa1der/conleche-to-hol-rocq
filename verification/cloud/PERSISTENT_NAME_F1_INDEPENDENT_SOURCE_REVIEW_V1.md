# Independent source review of persistent-name F1 companions

The two frozen F1 modules pass this source review with no blocking finding.
Their statements and proof structure implement the recommended minimal F1
increment: old-live denotation/rank transport and representation-overlay
preservation for concrete persistent name operations. No proof compilation,
kernel acceptance, execution authorization or queue replacement follows from
this result. `ready=false`, `proof_acceptance=false`, and
`full_port_complete=false` remain explicit.

Reviewed source identities:

- `AguaLArenaTypedNamePersistentDenotation.v`:
  `77742e81a5dec8a631c5f824d6d4912dad91a5429e0c0c5ba35db8c8b72d76d6`.
- `AguaLArenaTypedNamePersistentOverlays.v`:
  `05b465d4ca216ef5756f137a72c7678546ed3555964caebe5ea2f7ed1dce2ade`.
- Candidate manifest:
  `a3e8a8d98205025833fe1361dd0a5b62119d58d5caca346c2d5e9a2c7b8a4f1f`.
- Preparation record:
  `5d3857213f91459a6791dbb3a309f9074408646d2e6e520d8a95e606c18509f2`.
- Dependency plan:
  `d45ce0ac0ee74967eb5aeed2ce151e1f6c19b567b2b99ccb9df246210470be7e`.

The full 183 source lines and all 11 proof scripts were inspected against the
definitions and exact supporting lemmas. The dependency excerpts and hashes
are retained in the independent `source-checks.json`.

## Denotation and old-rank transport

`n_persistent_append_denote_aux_old` inducts on the supplied finite fuel. At
zero both evaluations return `None`; at positive fuel the original live view
and `n_persistent_append_view_mono` give the same original constructor in both
stores. Anonymous names finish immediately. String and numeric names recurse
on the same saved parent, whose original liveness follows from
`NRankAt.n_rank_children`. Thus the equality covers every finite fuel, including
insufficient fuel, and never assumes an old handle denotes the newly appended
view. Both persistent and visible scratch old handles are covered.

No WF condition on the appended view or final store is needed for this narrow
old-handle result. The original `NRankAt` is retained as a premise; it supplies
the old child relation. Concrete `nPersistentAppend` changes only the persistent
table tail and leaves the original scratch tables/mode intact. An invalid or
out-of-capacity raw append is not asserted to produce a well-formed new node.

`n_persistent_append_denote_old` unfolds only the final canonical denotation,
using its actual fuel `S(nNodeCount(nPersistentAppend ...))`. Finite-fuel
transport changes the store argument back to the original store while keeping
that fuel. `n_denote_aux_rank_canonical` then compares it with original
canonical denotation, using `n_persistent_append_node_count` and
`n_rank_below_node_count`. This is a sufficient-fuel argument for the existing
pure evaluator; it neither assumes the old and new count-based fuels are
equal nor constructs sufficient fuel for an actual interpreter/native call.

The two checked-denotation companions split the exact
`nPersistentInternChecked` definition. A persistent hit returns the original
store. On a miss, a successful capacity branch returns the concrete append;
the failed branch contradicts `Some`. The append lemmas therefore provide
both finite-fuel and canonical old-handle transport. There is no arbitrary
final-store view/denotation relation supplied as a premise.

`n_persistent_checked_rank_old` follows the actual
`nPersistentInternRank` branch: a hit retains the input rank function; a miss
uses `nPersistentAppendRank`, whose original-view test retains the rank of
every old live handle, including scratch handles. Its successful checked-call
premise is harmless although the old-live rank equality itself also follows
directly from these two rank branches. It introduces no new-rank validity or
recursive-parent assumption.

## Numeric and string overlays

`NViewNumbersFit` adds exactly the missing numeric payload predicate. It is
`True` for anonymous and string constructors and the existing
`NameNumberFits` for a numeric constructor. It does not replace or redefine
`NStoreNumbersFit`, `NStoreStringsValid`, `NViewStringsValid`, full `NWFAt`, or
eleven-clause `NPromotionWFAt`.

`n_table_push_numbers_fit` treats all three constructors. Anonymous/string
pushes leave the numeric table unchanged. A numeric push splits the node
lookup using `n_nth_error_append_one`: the appended row uses the explicit
new payload bound, and every other row uses the original table overlay.
This is exact natural-number representability, not equality modulo a word.

The persistent numeric and string append companions preserve the old scratch
overlay verbatim and use the corresponding table-push preservation lemma for
the persistent table. String validity comes from the existing
`n_table_push_strings_valid`, whose only nontrivial payload case is a string.
Neither proof assumes cleared-image WF, scratch-table freshness, flag
canonicalization, a scratch miss, or any physical memory frame.

The two checked overlay lemmas require new payload validity only under the
explicit condition `nTableFind(nPers st)v=None`. Hits retain the original
store and hence its overlays. Successful misses select the actual append and
apply the conditional payload premise. The combined theorem merely derives
and pairs these two preservation results. Existing malformed lookup entries
are not silently validated: these lemmas assert overlay preservation, not
returned-node liveness, exact view or canonical meaning of the new result.
Those stronger facts still require the existing WF/checked-operation theorem
and later physical execution composition.

## Frozen dependency and scope checks

The independent checker iterated only explicit source/control paths. It
rehashed all 696 source files and independently parsed their local imports:
6,692 edges, including exactly 17 added imports across the two companions.
It also reconstructed the dependency traversal from the target list.

Every existing 694-module row, import list and source hash is identical to the
frozen persistent-string plan. The entire old order is the exact prefix of the
new order; the only suffix is the two named F1 modules. The new target list is
the unchanged old target list followed by those same two modules. No existing
prerequisite was added or replaced. Both source-pin maps agree with their
respective plans, and the archived companion bytes equal the current source.

All 781 bound source/control inventory entries and 794 combined independently
recorded inputs matched before and after the review. All 11 theorem statements
match their frozen statement hashes, have complete `Print Assumptions`
coverage, and have lexical `Proof`/`Qed` pairs. No admission, axiom/parameter,
aborted proof or unchecked-cast token was found in the two new modules. These
are source observations, not elaboration or kernel results.

The provisional dependency plan still needs the actual dependency-tool
comparison and proof checks at the appropriate future gate. This review does
not change the queued 694 batch or authorize a 696 replacement. It performed
no compiler, dependency-tool, HOL, kernel, native job or proof-lock operation,
and read no live build/prefix/object/result artifacts. The only native-cache
paths read were explicitly referenced reconstructed generated `.v` sources;
no directory scan was performed there. No existing source or control was
edited and no commit was made.

F2/F3 actual numeric/anonymous brackets, memo codec/soundness/frames, guarded
readers, recursive parent construction and the remaining F4-F9 composition
remain open. These F1 results also do not establish full AM/error identity,
synchronized four-store WF, successful-run/resource construction, physical
scratch reset, saved-top/generation/epoch behavior, native compiler/ABI/ISA
refinement or final recursive audits. All accepted counts remain unchanged.
