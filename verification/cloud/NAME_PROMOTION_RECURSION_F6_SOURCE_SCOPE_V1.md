# F6 typed checked name recursion source candidate

This source-only increment follows `RECURSIVE_NAME_PROMOTION_DESIGN_V1.md`
and the F5 root authorization in `name-promotion-reader-f5-root-source-review-v1.json`,
SHA256 `2d81efb6456493f9ed67c33df69f7e011d43e868ce21944e63307082295aa6ac`.
No proof tool, live runtime, build/prefix/object, native/HOL job, proof lock or
commit is involved. F7–F9 remain separately gated.

Four new modules contain 482 lines and 22 proposed proof scripts:

- `AguaLArenaTypedNamePromotionChecked` defines the concrete option-valued
  name-component evaluator. Fuel zero fails before persistence; at positive
  fuel a persistent input returns unchanged. A scratch memo hit precedes the
  view read. Anonymous performs checked persistent interning with no child
  call, including at zero remaining fuel. String and number recurse on the
  parent at the single predecessor, then intern the rebuilt node with the
  original payload. Successful finishing overrides the original key in the
  returned recursive memo. The operation adds no validity, capacity-on-hit,
  scratch-miss or recursive-success guard.
- `AguaLArenaTypedNamePromotionMeaning` provides local constructor and
  canonical-meaning composition lemmas. Before and after immediate views
  have their respective parents; they are never assumed equal. These local
  lemmas take parent meaning equality, which the public recursion theorem
  derives from induction and old-live transport.
- `AguaLArenaTypedNamePromotionExtension` packages the proved preservation
  of old live views, derived words, scratch tables, mode, old ranks, every
  finite-fuel denotation and canonical denotation. Reflexive and transitive
  instances compose concrete checked persistent steps. Canonical equality
  uses rank-based fuel transport even when the node count grows.
- `AguaLArenaTypedNamePromotionSuccess` proves successful evaluator results
  under the INITIAL eleven-clause `NPromotionWFAt`, live input, numeric-fit
  and string-validity overlays, and explicit semantic memo soundness. It
  threads an existential rank through each `nPersistentInternRank`, derives
  the parent recursively, preserves all eleven clauses and both overlays,
  and returns a live persistent result with the original canonical meaning.
  The returned memo is sound after overriding insertion. Empty logical memo
  and a concrete common `Some name` are corollaries. Old live ranks and
  denotations remain available in the postcondition.

The memo is the existing typed bounded-handle function with explicit
`nParentEq` update. No functional-extensionality axiom or physical-bit-to-live
inference is introduced. Soundness is an initial semantic invariant, stronger
than a bounded physical value relation. The public theorem has no supplied
recursive result, guessed store, endpoint frame, same-parent identity, final
meaning equality or callback premise. Capacity failure remains an actual
`None` result of `nPersistentInternChecked`; this is successful-run partial
correctness, not allocation or recursion totality.

The anchored source audit reads pinned
`vendor/con-ron/ConRon/Arena/Promote.lean:88–105`, checks the seven ordered
branch/update cases, the two predecessor-fuel child calls, and the exact
checked-intern/override finish definition. This audit is textual evidence,
not Lean-to-Rocq formal refinement. The model retains Nat numeric payloads and
the established UTF-8-byte name representation. It projects only the name
store/memo component and forgets exact source errors through `option`.

No interpreter-fuel relation, raw-word decoding, actual Fn1347/Fn1307
composition, second physical memo probe, epoch clear, pool copying, scratch
reset, level/list promotion, synchronized four-store/AM or native/HOL result
is claimed. The logical empty memo corollary is not an actual clear theorem.
A bounded helper source pass read the four modules and existing signatures;
its absence of findings is not elaboration, guardedness, tactic execution,
kernel checking or independent whole-packet acceptance.

The old 861 F5 and 855/751/739/696/694 controls stay immutable. A new 861 v2
base updates only the approved PersistentOps proof-step hash relative to old
F5. It also retains the prior approved NameKind binder repair. Against the
original 855/694 baseline, these are exactly the two authorized source deltas:

- `NameLiveSliceFrame`: `bccf4d56…` to `3e78d1fa…`, the explicit NameKind binder.
- `TypedNamePersistentOps`: `d8881152…` to `805e7aaf…`, explicit arguments to
  `n_at_new_absent` and its existing freshness proof; statements unchanged.

Both exact byte replacements are verified from historical repository source
snapshots. No failed-generation build or archive is reopened. The additive
865 plan preserves the full corrected861 order/rows/targets before adding
four new targets, with no additional existing prerequisites. It has 8,505
local import edges. The separate frozen694 v3 launch packet is untouched.
All 1,063 inherited root inputs, bound controls and current865 sources are
rehashed before and after preparation. New source snapshots, all 22 theorem
statements/assumption-audit targets, source audit and both deltas are frozen.

Independent source review and actual dependency, compiler, kernel, assumption
and correspondence audits remain pending. `ready=false`,
`execution_authorization=false`, `proof_acceptance=false`, and
`full_port_complete=false` throughout.
