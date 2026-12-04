# F8-B1 independent source review: actual persistent interner memo frames

**Disposition: source candidate clear within the authorized B1 scope.** No mathematical statement or proof-source blocker was found. This review is not Rocq elaboration, compilation, a kernel or assumption audit, actual recursive promotion correctness, or native/HOL/x64 correspondence. All execution and acceptance flags remain false; `full_port_complete=false`. B2–B4, the paired actual theorem, its corollaries, and F9 are not proved by this packet.

Reviewer `/root/persistent_promotion` did not author this module. Review inputs are finite retained repository source and metadata. The four generated `.v` paths in the plan were resolved only to already retained repository snapshots with their exact expected hashes. No current generated path, runtime prefix, compiled artifact, provider, process, proof tool, archive, lock, or Git operation was used. No candidate or historical control was changed.

## Authority and source-map verification

The review read the complete root F8 design clearance `360d29624c6ca837f31958b660e0f5683292cd6be93f58a95a5399eca437271f`, peer design review `e15a1bc08691e358094ac8108cd1ee2abe10e2b0cf28a64237b2b3c5eaa08fc2`, the complete design and B1 scope, the new 184-line module and all three proof scripts, and the relevant existing success records, actual string interface, preparation/bracket, reflag and memo-frame definitions/proofs.

Candidate source `rocq/AguaLArenaNamePromotionInternerMemo.v` is pinned at SHA-256 `b4751218a815f912428a969af4f670b8f3ac5ce730833d7db95ac6f67198e570`. The author manifest is `ac211055e7e1f41844e72604e63e6b58c2e5de540dc3130c97279805c8f2f9cb`; the complete dependency map is `26dd4db435d8b8d0ad7fe9e009ca40a8311ef4748bca0fb366bc7ac75cb2fe64`; source pins are `95bbd61f0869dff6eb7afd0fc621dc239bc735734283e69c55257706f22c3090`.

An independent position-preserving nested-comment/string scanner reconstructed every local import from all 872 sources. A separate worklist recomputed the exact target prerequisite closure; every prerequisite precedes its importer in the complete order. The result is 872 modules, 8,601 local edges, and 37 targets. The 871-row historical base is preserved with precisely one authorized old-row hash update, PersistentOps `805e7aaf0b864bbbebafe7e19dac2c90dfbd36c84af9e524b2be1891e8f785a9` to `7c53986f3a8f471ec65aa63705cbcbf99858dfd045bfdc79306bc3c738f44349`, under root repair `e20044671cd2777da64d5a5949f243adb52a672b57d082af0df5d6435cad829a`. Thus the precise counts are 870 unchanged old rows, one repaired old row, and one added row. Old order/targets are exact prefixes; other plan fields are unchanged. The old maps retain the old source pin.

The independent checker binds and rehashes 919 retained files, including all 73 root-design bound inputs, author control/source before-and-after inventories, source snapshots, complete plans/pins, and its own new source. All remained unchanged. Fourteen parser/map fixtures include three positive cases and eleven refusals: nested comments, quoted dependency text, standard-library qualified imports, malformed strings/comments, unsupported directives/qualified local imports, missing pins, stale or unauthorized old hashes, dropped targets, reordered modules, and omitted new imports. This is provisional source analysis, not authoritative `coqdep` output.

The three complete public statements exactly match the frozen declaration statements. There are three `Proof`/`Qed` scripts and three requested assumption-print commands; no new `Axiom`, `Parameter`, `Conjecture`, `Admitted`, or `admit` declaration appears. The print commands have not been executed, and their presence is not an assumption audit.

## Public assumptions and complete memo result

Each theorem adds an initial `NamePromotionMemoPhysical (heap state) memo` to the existing physical interner context and an actual successful `pi_n*` invocation. The logical map `memo` may be nonempty. The original eleven-clause promotion WF, stores, slices, pool, literal/template code lookups, and constructor-specific requirements remain explicit. Number retains `NStoreNumbersFit`; number and string retain live persistent parents; string retains its original `StringQuery` and exact WordBases/helper lookups. The nullary `growth` parameter belongs to the existing exact push-code template and does not introduce a semantic callback.

The postcondition existentially returns the same existing `PersistentAnonPromotion`, `PersistentNumberPromotion`, or `PersistentStringPromotion` record, plus `MemoFrame namePromotionMemoSchema (heap state) (heap final)` and physical representation of the same map at `heap final`. No success record, chosen intermediate store, final frame, final WF, recursive result, or semantic endpoint is an input. The public `final` is tied to the actual successful invocation, as required for partial correctness.

MemoFrame is the full existing three-conjunct relation: equality of words for array146, equality of its control140 read, and equality of control-array length. It is not merely an unchanged logical lookup on selected keys. `name_memo_physical_frame` transports the complete representation predicate, including header/shape/entry/uniqueness/reachability obligations, through that frame. Its value codec is independent of other changing memory, so preserving this exact frame suffices. The result does not claim semantic memo soundness under a changed typed store; that separate F4 checked-store transport belongs in B4.

## Anonymous and number frame chains

The first two proofs apply their existing actual success theorem to derive the old record and all intermediate witnesses. The retained `persistent_anon_off_frame` or `persistent_number_off_frame` relates the cleared original memory to the actual `interAfter` heap. The corresponding final-memory projection identifies `heap final` with `reflagMemory (heap interAfter) saved`.

Their frame chains are exactly:

```
heap state
  -- reflag W0 --> reflagMemory (heap state) (W 0)
  -- actual ConstructorFrame CAnon/CNum --> heap interAfter
  -- reflag saved --> heap final
```

`name_memo_reflag_frame` applies to every saved word. `name_memo_constructor_frame` derives the memo frame from the concrete constructor write exclusions, without pretending memo146 is a member of `walkMemos`. Two transitivity applications join the actual endpoints. The original result record is returned unchanged, then initial physical representation transports to the final memory. No new capacity, hit/miss, or successful-growth assumption is added.

## String: recovery of the omitted actual constructor frame

The existing `PersistentStringPromotion` record intentionally lacks a constructor-frame projection, but retains the actual copy preparation, bracket, arguments, and restored final-memory equation. B1 uses those precise fields rather than changing the record or assuming its missing frame.

`persistent_string_preparation` supplies physical NameStores, slices, the query at `locals ready 1`, its low-offset bound, and the actual `PoolCopyFrame (heap state) (heap ready)`. Reflag transport derives the physical cleared context for `nReflag st false` at `piNStrCleared ready saved`; it does not derive or require promotion WF of that temporary typed image. The low offset proves the conditional low-offset premise of `string_actual_typed`, regardless of the antecedent flag equality.

The retained bracket exposes exactly

```
invoke p (exec p fuel) "intern_nstr"
  [locals ready 0; locals ready 1; locals ready 2]
  (piNStrCleared ready saved) = Ok ([encode h], interAfter).
```

The retained argument equalities rewrite only parent and length. `string_actual_typed` is applied to this same execution, at the same `fuel`, same cleared state, same return list and same `interAfter`. Its explicit premises contain no promotion WF. The recovered `ConstructorFrame CStr` therefore relates the cleared `ready` memory to the actual retained `interAfter` memory.

This second observation introduces `observed` and `observedStore` witnesses, but B1 uses only its physical frame. It returns the original `Post` and original witnesses, so no equality between the fresh observed typed witnesses and the original ones is required. There is no endpoint substitution or guessed typed store hidden in this step. If a later companion repackages those typed witnesses, it must separately identify them through the checked-operation equations.

The string frame chain is exactly:

```
heap state
  -- retained PoolCopyFrame --> heap ready
  -- reflag W0 --> reflagMemory (heap ready) (W 0)
  -- same actual ConstructorFrame CStr --> heap interAfter
  -- reflag saved --> heap final
```

The final rewrite is the old record's exact restored-memory equation, and the old record retains that `saved` is the original scratchFlag word. The memo frame does not depend on whether preparation copied or skipped the copy. No raw scratch-byte frame is inferred from the broad constructor frame; no error restoration or reset property is asserted.

## Remaining boundaries

The source proof follows the approved B1 route and preserves the existing statements and assumptions. Its physical memo result is suitable for later composition, provided the actual recursive child supplies the required persistent live parent and the distinct semantic memo-soundness argument is included. Nothing here proves B2's arm equations, B3's probe/read/local normalization, B4's complete context package, the paired actual recursion theorem, termination/totality, other memo or four-store frames, reset, or F9.

All 184 lines remain an uncompiled candidate in this review. The full dependency closure still needs actual source revalidation, authoritative dependency analysis, fresh compilation, recursive kernel/assumption checks, and root-approved evidence collection. No actual proof result is inferred from source similarity to existing proofs or from this independent review.
