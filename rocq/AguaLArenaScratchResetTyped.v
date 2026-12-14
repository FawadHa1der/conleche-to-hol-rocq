(** Source-only composition of the literal successful zero reset with the
    existing typed drop laws. The initial typed invariant is not inferred
    from physical NameStores. Each memory read uses its own canonical fuel. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaNameStringSlices AguaLArenaPool
  AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation
  AguaLArenaTypedNameWF AguaLArenaTypedNamePromotionWF AguaLArenaTypedNameStringBytes
  AguaLArenaScratchResetCode AguaLArenaScratchResetNameStores.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaNameStringSlices AguaLArenaPool
  AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation
  AguaLArenaTypedNameWF AguaLArenaTypedNamePromotionWF AguaLArenaTypedNameStringBytes
  AguaLArenaScratchResetCode AguaLArenaScratchResetNameStores.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaScratchResetTyped.

Record ScratchResetTypedPost hashes st rank before final : Prop := {
  scratch_typed_wf:NWFAt hashes(nDropScratch st)rank;
  scratch_typed_numbers:NStoreNumbersFit(nDropScratch st);
  scratch_typed_strings:NStoreStringsValid(nDropScratch st);
  scratch_typed_stores:NameStores(nStoreGraph(nDropScratch st))(heap final);
  scratch_typed_pool:PoolOK(heap final);
  scratch_typed_slices:NameStringSlices(heap final);
  scratch_typed_persistent:forall h,persistent h=true ->
    nDenote(nDropScratch st)h=nDenote st h;
  scratch_typed_readback:forall h : handle NameKind, persistent h=true ->
    denoteMemorySyntaxName(heap final)(Datatypes.S(nNodeCount(nDropScratch st)))(encode h)=
    denoteMemorySyntaxName(heap before)(Datatypes.S(nNodeCount st))(encode h)
}.

Theorem scratch_reset_success_typed hashes p fuel st rank state values final :
  lookup p "scratch_reset"=Some exactScratchReset ->
  NPromotionWFAt hashes st rank -> NStoreNumbersFit st -> NStoreStringsValid st ->
  NameStores(nStoreGraph st)(heap state) -> PoolOK(heap state) -> NameStringSlices(heap state) ->
  invoke p(exec p fuel)"scratch_reset"[W 0]state=Ok(values,final) ->
  ScratchResetTypedPost hashes st rank state final.
Proof.
  intros Code WF Fits Strings Stores Pool Slices Run.
  destruct(scratch_reset_success_nDropScratch_pool p fuel state values final st
    Code Stores Pool Slices Run)as[AfterStores[AfterPool AfterSlices]].
  pose proof(n_store_numbers_fit_drop st Fits)as AfterFits.
  constructor.
  - exact(n_promotion_drop_full hashes st rank WF).
  - exact AfterFits.
  - exact(n_drop_strings_valid st Strings).
  - exact AfterStores.
  - exact AfterPool.
  - exact AfterSlices.
  - intros h Persistent;exact(n_promotion_drop_denotation hashes st rank h WF Persistent).
  - intros h Persistent.
    rewrite(n_denote_memory(nDropScratch st)(heap final)h AfterFits AfterStores).
    rewrite(n_denote_memory st(heap state)h Fits Stores).
    exact(n_promotion_drop_denotation hashes st rank h WF Persistent).
Qed.
End AguaLArenaScratchResetTyped.
Print Assumptions AguaLArenaScratchResetTyped.scratch_reset_success_typed.
