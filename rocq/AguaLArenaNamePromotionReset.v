(** Conditional composition of actual promote_n success and actual literal
    scratch_reset(0) success. PNActualPost is derived, not assumed. Its memo
    and slice-keep evidence belongs to the promotion interval only. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaNameStringSlices AguaLArenaPool
  AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation
  AguaLArenaTypedNameRank
  AguaLArenaTypedNamePromotionWF AguaLArenaTypedNameStringBytes
  AguaLArenaTypedNamePromotionExtension AguaLArenaTypedNamePromotionChecked
  AguaLArenaTypedNamePromotionSuccess AguaLArenaNamePromotionActualContext
  AguaLArenaNamePromotionActualPost AguaLArenaNamePromotionActualCorollaries
  AguaLArenaScratchResetCode AguaLArenaScratchResetTyped.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaNameStringSlices AguaLArenaPool
  AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation
  AguaLArenaTypedNameRank
  AguaLArenaTypedNamePromotionWF AguaLArenaTypedNameStringBytes
  AguaLArenaTypedNamePromotionExtension AguaLArenaTypedNamePromotionChecked
  AguaLArenaTypedNamePromotionSuccess AguaLArenaNamePromotionActualContext
  AguaLArenaNamePromotionActualPost AguaLArenaNamePromotionActualCorollaries
  AguaLArenaScratchResetCode AguaLArenaScratchResetTyped.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNamePromotionReset.

Theorem promote_n_then_reset_success promotionFuel resetFuel hashes p growth st rank memo h f
  state promotionValues middle resetValues final :
  PNCode p growth -> PNContext hashes st rank memo(heap state) -> NLive st h ->
  lookup p "scratch_reset"=Some exactScratchReset ->
  invoke p(exec p promotionFuel)"promote_n"[f;encode h]state=Ok(promotionValues,middle) ->
  invoke p(exec p resetFuel)"scratch_reset"[W 0]middle=Ok(resetValues,final) ->
  exists nextMemo result after afterRank,
  nPromoteChecked hashes(Z.to_nat(U f))memo st h=Some(nextMemo,result,after) /\
  PNActualPost hashes st rank h state promotionValues middle nextMemo result after afterRank /\
  ScratchResetTypedPost hashes after afterRank middle final /\
  persistent result=true /\
  (exists name,nDenote st h=Some name /\ nDenote(nDropScratch after)result=Some name /\
    denoteMemorySyntaxName(heap state)(Datatypes.S(nNodeCount st))(encode h)=Some name /\
    denoteMemorySyntaxName(heap final)(Datatypes.S(nNodeCount(nDropScratch after)))(encode result)=Some name) /\
  (forall old,NLive st old -> persistent old=true ->
    nDenote(nDropScratch after)old=nDenote st old /\
    denoteMemorySyntaxName(heap final)(Datatypes.S(nNodeCount(nDropScratch after)))(encode old)=
    denoteMemorySyntaxName(heap state)(Datatypes.S(nNodeCount st))(encode old)).
Proof.
  intros Code Context Live ResetCode PromotionRun ResetRun.
  destruct(promote_n_actual_denotes promotionFuel hashes p growth st rank memo h f
    state promotionValues middle Code Context Live PromotionRun)
    as[nextMemo[result[after[afterRank[Computed[Post[name[InitialMeaning PromotedMeaning]]]]]]]].
  pose proof(pn_actual_semantic hashes st rank h state promotionValues middle
    nextMemo result after afterRank Post)as Semantic.
  pose proof(scratch_reset_success_typed hashes p resetFuel after afterRank middle resetValues final
    ResetCode
    (n_promote_post_wf hashes st rank h nextMemo result after afterRank Semantic)
    (n_promote_post_numbers hashes st rank h nextMemo result after afterRank Semantic)
    (n_promote_post_strings hashes st rank h nextMemo result after afterRank Semantic)
    (pn_actual_stores hashes st rank h state promotionValues middle nextMemo result after afterRank Post)
    (pn_actual_pool hashes st rank h state promotionValues middle nextMemo result after afterRank Post)
    (pn_actual_slices hashes st rank h state promotionValues middle nextMemo result after afterRank Post)
    ResetRun)as ResetPost.
  pose proof(n_promote_post_persistent hashes st rank h nextMemo result after afterRank Semantic)
    as Persistent.
  assert(FinalMeaning:nDenote(nDropScratch after)result=Some name).
  { rewrite(scratch_typed_persistent hashes after afterRank middle final ResetPost result Persistent).
    exact PromotedMeaning. }
  pose proof(pn_context_numbers hashes st rank memo(heap state)Context)as InitialFits.
  pose proof(pn_context_stores hashes st rank memo(heap state)Context)as InitialStores.
  pose proof(scratch_typed_numbers hashes after afterRank middle final ResetPost)as FinalFits.
  pose proof(scratch_typed_stores hashes after afterRank middle final ResetPost)as FinalStores.
  exists nextMemo,result,after,afterRank.
  split;[exact Computed|split;[exact Post|split;[exact ResetPost|split;[exact Persistent|split]]]].
  - exists name;split;[exact InitialMeaning|split;[exact FinalMeaning|split]].
    + rewrite(n_denote_memory st(heap state)h InitialFits InitialStores);exact InitialMeaning.
    + rewrite(n_denote_memory(nDropScratch after)(heap final)result FinalFits FinalStores);exact FinalMeaning.
  - intros old OldLive OldPersistent.
    assert(OldMeaning:nDenote(nDropScratch after)old=nDenote st old).
    { rewrite(scratch_typed_persistent hashes after afterRank middle final ResetPost old OldPersistent).
      exact(n_promotion_ext_denote st rank after afterRank
        (n_promote_post_extension hashes st rank h nextMemo result after afterRank Semantic)old OldLive). }
    split;[exact OldMeaning|].
    rewrite(n_denote_memory(nDropScratch after)(heap final)old FinalFits FinalStores).
    rewrite(n_denote_memory st(heap state)old InitialFits InitialStores);exact OldMeaning.
Qed.
End AguaLArenaNamePromotionReset.
Print Assumptions AguaLArenaNamePromotionReset.promote_n_then_reset_success.
