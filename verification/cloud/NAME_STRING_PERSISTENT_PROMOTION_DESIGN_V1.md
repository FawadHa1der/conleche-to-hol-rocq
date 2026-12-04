# Persistent string-name promotion after the saved-flag bracket

Source design only. No new Rocq definition or proof has been implemented or run. All existing 628/492/1216 inputs remain unchanged; readiness, proof acceptance and full-port completion remain false. The companion JSON binds the precise source declarations and pinned upstream text used below.

The next bounded result is successful `pi_nstr` execution → checked persistent string interning → restored eleven-clause `NPromotionWFAt`. It preserves the complete typed scratch tables and the actual pool payload/query. It does not require `NWFAt` or `NPromotionWFAt` at the temporary flag-cleared memory. Physical epoch reset and the recursive promotion walk remain separate obligations.

## 1. Operations and rank to define separately

Pinned `ConRon/Arena/Store.lean` defines `NStore.internPersistent` by a persistent-table lookup and, on a persistent miss, a tier-0 push. It never probes the scratch cons table. This is different from ordinary `nStoreIntern` on an enabled store: a matching scratch entry must not suppress the persistent append. `Monad.internPersistentN` checks persistent capacity only on that persistent miss. The relevant correspondence is `PromoteTwin.internPersistentN_eq`, restricted here to the NStore component; the four-store `FlagsEq`/AState lift is not included.

Proposed names and exact equations (specification notation, not an implemented `.v` module):

```text
nPersistentFresh st v := nFreshHandle (nPers st) v (HW 0)
nPersistentAppend hashes st v :=
  MakeNStore
    (nTablePush (nPers st) v (nStoreDerOfView hashes st v)
                (nPersistentFresh st v))
    (nScr st) (nScratchOn st)
nPersistentIntern hashes st v :=
  match nTableFind (nPers st) v with
  | Some h => (st,h)
  | None   => (nPersistentAppend hashes st v,nPersistentFresh st v)
  end
nPersistentCapOK st v := Z.of_nat (nTableSizeOf (nPers st) v) < nameIndexCap
nPersistentInternChecked hashes st v :=
  match nTableFind (nPers st) v with
  | Some h => Some (h,st)
  | None => if Z.of_nat (nTableSizeOf (nPers st) v) <? nameIndexCap
            then Some (nPersistentFresh st v,nPersistentAppend hashes st v)
            else None
  end
NViewPersistent v := forall c, In c (nChildren v) -> persistent c = true
nPersistentAppendRank st rank h :=
  match nStoreView st h with
  | Some _ => rank h
  | None => nTableCount (nPers st)
  end
nPersistentInternRank st rank v :=
  match nTableFind (nPers st) v with
  | Some _ => rank
  | None => nPersistentAppendRank st rank
  end
```

The rank update must observe the ORIGINAL store, not its off image. Old live scratch ranks stay fixed; the fresh persistent node receives the OLD persistent count. `nAppendRank (nReflag st false) rank` forgets scratch liveness, while `nAppendRank st rank` at an enabled store assigns the total count rather than the persistent count. Neither is the desired update. This is the explicit rank argument in pinned `NStore.wf_push_pers'`.

First prove the flag-image equation from the concrete definitions:

```text
NViewPersistent v ->
nPersistentInternChecked hashes st v =
  option_map (fun '(h,offAfter) => (h,nReflag offAfter (nScratchOn st)))
    (nStoreInternChecked hashes (nReflag st false) v).
```

There is no WF or capacity premise here. The child-persistence condition supplies `nStoreDerOfView hashes (nReflag st false) v = nStoreDerOfView hashes st v` via `n_reflag_persistent_derived` and `n_der_of_view_congr`. Both checked operations decline the same persistent miss at capacity; hits require no spare capacity. Define the operation independently as above, then prove this equation; do not define it as an opaque endpoint relation or require the equation as a caller premise.

## 2. Preserve exactly eleven clauses on the restored store

The first new constructive theorem should be the persistent append theorem:

```text
NPromotionWFAt hashes st rank -> NViewOK st v -> NViewPersistent v ->
nPersistentCapOK st v -> nTableFind (nPers st) v = None ->
NPromotionWFAt hashes (nPersistentAppend hashes st v)
  (nPersistentAppendRank st rank).
```

No scratch-table miss is permitted as an added premise. Existing scratch rows, cons entries and derived words remain verbatim in `nScr`; a scratch hit and a newly appended persistent hit may coexist. The existing full-WF `n_append_wf_at` requires both table misses and the twelve-clause invariant, so it cannot be applied to the off image or used unchanged here. Reuse its concrete table lemmas, not its stronger premise.

| Preserved clause | Constructive argument |
|---|---|
| Child liveness, strict rank, persistent-child condition | Invert the concrete persistent push. Old rows retain their views and live ranks; new children are live by `NViewOK` and persistent by `NViewPersistent`, hence their old ranks are below the old persistent count. |
| Persistent rank bound | Old persistent ranks remain below the old count; the new node has the old count, below the incremented count. |
| Scratch rank bound | Scratch views and ranks remain unchanged; total node count grows by one. |
| `consP` | Concrete `n_table_find_push`, new-handle identity and the genuine persistent miss. |
| `consS` | Exact scratch table equality and unchanged mode; scratch views are unchanged. No cross-tier freshness argument. |
| Derived recurrence | Sized-table old-derived preservation, exact new derived word, and live-child derived preservation. |
| Both sizing and both capacity clauses | Concrete persistent push sizing/capacity plus unchanged scratch tables; strict capacity is needed only for the new persistent row. |
| Scratch-off | Original mode and scratch table are unchanged, so the original implication applies verbatim. |

Then derive the checked theorem from an actual checked result:

```text
NPromotionWFAt hashes st rank -> NViewOK st v -> NViewPersistent v ->
nPersistentInternChecked hashes st v = Some (h,ns) ->
NPromotionWFAt hashes ns (nPersistentInternRank st rank v) /\
persistent h = true /\ nStoreView ns h = Some v /\
nStoreDerived ns h = nStoreDerOfView hashes st v /\
nScr ns = nScr st /\ nScratchOn ns = nScratchOn st /\
(forall i u, nStoreView st i = Some u -> nStoreView ns i = Some u) /\
(forall i, NLive st i -> nStoreDerived ns i = nStoreDerived st i).
```

The checked-success premise is appropriate inside this typed lemma. In the public physical theorem it must be a derived conclusion of actual `intern_nstr` execution. Capacity is similarly derived on a persistent miss; it is not a supplied physical endpoint or unconditional hit requirement. Hit persistence and view follow from the input `consP`, not from an arbitrary table entry alone.

## 3. Compose the actual memory states in their source order

Use the states actually returned by `pi_nstr_literal_prepared`:

```text
m0 -- optional actual pool_copy0 --> mCopy
   -- save raw flag; exact CTL[1] := 0 --> mOff
   -- actual intern_nstr invocation --> mIntern
   -- exact CTL[1] := saved --> mFinal
```

Here `m0 = heap state`, `mCopy = heap ready`, `saved = scratchFlag m0`, `oCopy = locals ready 1`, `mOff = reflagMemory mCopy (W 0)`, and `mFinal = reflagMemory mIntern saved`. The copy happens BEFORE saving and clearing the flag. All callee invocations and the intermediate states come from the original successful `invoke`, not from a user-supplied postcondition callback.

Apply `typed_name_stores_reflag`, `name_string_slices_reflag`, `string_query_reflag` and `reflag_pool_ok` to the prepared context. This gives full `NameStores (nStoreGraph (nReflag st false)) mOff`, both-tier slices, and the low query, while keeping all typed scratch tables. It does **not** give transient or full WF for `nReflag st false`: its scratch-off clause fails when scratch is retained, and its scratch-view/cons relation must not be silently weakened.

Now apply `string_actual_typed` to the actual nested call, with the off-image store and `oCopy`. That theorem needs no typed WF. Its offset implication is discharged by the already derived `U oCopy < 2^40`. It supplies `values=[encode h]`, the concrete ordinary checked result, final complete `NameStores`, final slices and `ConstructorFrame CStr mOff mIntern`. Convert the checked result with the proved persistent operation equation. Reflag its final graph with the exact saved word, then apply the new checked promotion theorem to the ORIGINAL `st` and `rank`.

The public program premise is only exact code lookup: `pi_nstr=Fn1282`, `pool_copy0=Fn1314`, `pool_alloc0=Fn1312`, plus the existing six string helper lookups (`lit_hash`, `limbs_eq`, `nstr_match`, `nstr_find`, `nstr_push`, `intern_nstr`) and `WordBases CStr (W 67108864) (W 2214592512)`. For the loaded program the six existing `checker_*_lookup` certificates discharge those equalities. Do not call `intern_nstr`, `intern_nstr_raw`, `string_intern_full`, or `n_checked_spec` on the off image: those wrappers demand full `NWFAt`. Add a separately named loaded wrapper around the WF-free `string_actual_typed` if convenient.

The intended public successful-execution interface is:

```text
NPromotionWFAt hashes st rank ->
NLive st parent -> persistent parent = true ->
NameStores (nStoreGraph st) (heap state) -> NameStringSlices (heap state) ->
PoolOK (heap state) -> StringQuery (heap state) offset length payload ->
[the exact lookup/base equalities above] ->
invoke p (exec p totalFuel) "pi_nstr" [encode parent;offset;length] state
  = Ok (returned,final) ->
exists h ns ready saved offAfter,
  [the actual decomposition, calls, fuel relation and memory equations] /\
  returned = [encode h] /\ locals final = locals state /\
  nPersistentInternChecked hashes st (NString parent payload) = Some (h,ns) /\
  NPromotionWFAt hashes ns (nPersistentInternRank st rank (NString parent payload)) /\
  persistent h = true /\ nStoreView ns h = Some (NString parent payload) /\
  nStoreDerived ns h = nStoreDerOfView hashes st (NString parent payload) /\
  nScr ns = nScr st /\ nScratchOn ns = nScratchOn st /\
  NameStores (nStoreGraph ns) (heap final) /\ NameStringSlices (heap final) /\
  PoolOK (heap final) /\ PoolSlKeep (heap state) (heap final) /\
  StringQuery (heap final) offset length payload /\
  StringQuery (heap final) (locals ready 1) length payload /\
  scratchFlag (heap final) = saved /\ saved = scratchFlag (heap state) /\
  [the unchanged PiNStrPreparation identity-or-copy fact at ready].
```

The square brackets above expand to existing literal declarations, not new hypotheses asserting endpoints. A raw-parent corollary must retain `U pre < hmodulus` before rewriting `encode (decode pre)=pre`; no physical-word truncation is assumed harmless.

## 4. Exact flags, pool frames and scratch preservation

`saved` may be ANY word. `NameObserved` gives only `negb (eqb saved (W 0)) = nScratchOn st`; `name_stores_flag_bound` proves address room for CTL[1], not canonicality of its contents. No `saved=W0 or saved=W1` premise is necessary for this local theorem. The interner sees the actual stored `W0`; restoration writes the identical saved word. `StoreReflag.reflag_count` restricts its separate **tier** argument `t` to W0/W1 because `countAddress+t` can wrap for arbitrary `t`. It does not restrict the stored flag word `w`. The actual string code branches on nonzero and passes literal W0/W1 tiers. Whole-control reachability/canonicality remains unproved here; upstream `scratch_reset(f)` itself accepts arbitrary `f` and classifies it by nonzero.

Add a small constructive pool-frame helper from `ConstructorFrame CStr`: both pool arrays and PT0 are outside NSREC/NSSLOT/CTL; `protected_pool_top` preserves CTL[0]; `frame_sizes` preserves capacity. Therefore the interner preserves `PoolOK`, every existing `StringQuery`, both frontiers, and `PoolSlKeep` via `slkeep_pool_frame`. Reflag helpers preserve the same observations. Compose those facts with the ORIGINAL-memory `pi_prepared_keep` using `slkeep_trans`, retaining both the original and copied low queries.

Keep `PoolGrow0 m0 mCopy` only in the actual copy branch, exactly as `ScratchCopy0Result` supplies it. The skipped branch has the existing identity fact. Do not assert `PoolGrow0 m0 mFinal`: its `PoolCopyFrame` requires all control cells unchanged, whereas persistent string insertion may change CTL[36]. Do not reseed Grow0 at the allocated heap before the copy overwrites its newly allocated cells.

`nScr ns=nScr st` preserves every typed scratch node array, cons entry map and derived array for anonymous, string and numeric names. The persistent non-string typed tables also stay unchanged for this NString operation. Full final NameStores retains the corresponding semantic physical relations for BOTH tiers. **Raw physical scratch NSREC/NSSLOT byte-for-byte equality is a distinct stronger claim:** existing `ConstructorFrame CStr` permits both tiers of arrays 35/36 and both counters 36/37; it cannot establish that equality by itself. If that stronger frame is required in the public result, first prove a separately named persistent-branch tier frame from the same actual execution (W0 push, checked writes, and W0 fingerprint growth), preserving the tier-1 record array, tier-1 slot array and CTL[37]. The existing non-slot frame is insufficient for the slot array. This must be a derived actual-run lemma, never an assumed final-frame callback. Its proof is not implemented by this design.

Hash premises stay separate: `hashes:NameHashPrimitives` parameterizes the exact source derived recurrence; persistent child equality supplies its off-image transport. The physical FNV value is computed by actual `lit_hash` and prefix-mix execution and related to the current query by `string_query_actual_hash`. No equality between physical FNV and source `nameStringHash`/`nameMixHash`, no hash injectivity, and no final hash oracle is required or claimed. `StringQuery` already contains valid exact UTF-8 bytes and the input physical slice. Optional whole-table string-validity/numeric-fit and canonical heap-denotation corollaries must carry their original explicit overlays; they are not hidden in the eleven-clause invariant.

## 5. Completion boundary

Implement, independently review and kernel-check the concrete persistent operations/equation, eleven-clause preservation, pool frame and actual bracket composition in separately named modules and a fresh complete source map. This design changes none of the old plans, statements or drivers. No execution plan is authorized here.

The result would cover one successful finite `pi_nstr` call with an already-live persistent parent. It would not show that recursive `promoteN` constructs that parent, preserves the other nested stores, terminates, or handles arbitrary failures by restoring the flag. Later physical `scratch_reset`/`dropScratch` must separately derive reset counts, persistent preservation, saved-top restoration, generation-dependent scratch-slot invalidation and epoch wrap. Only then compose the existing typed `n_promotion_drop_full`; it is not a physical-reset theorem. Full NWF is not promised during or immediately after the persistent insertion, because cross-tier freshness may be intentionally false.
