(** F8 explicit corollaries. Empty logical memo still requires its actual
    physical representation; no reset is presumed. Nonvacuous meaning uses
    initial rank/liveness. Anonymous zero-source-fuel success remains conditional
    on the actual arm call and is not an existence or totality claim. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaNameStores
 AguaLArenaNameStringSlices AguaLArenaPool AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameProjection AguaLArenaTypedNameRank AguaLArenaTypedNameDenotation
 AguaLArenaTypedNamePromotionWF AguaLArenaTypedNameStringBytes
 AguaLArenaNamePromotionMemoCodec AguaLArenaNamePromotionMemoPhysical AguaLArenaNamePromotionMemoSound
 AguaLArenaTypedNamePromotionChecked AguaLArenaTypedNamePromotionSuccess AguaLArenaTypedNamePromotionArm
 AguaLArenaNamePromotionActualContext AguaLArenaNamePromotionActualPost AguaLArenaNamePromotionActual.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaNameStores
 AguaLArenaNameStringSlices AguaLArenaPool AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameProjection AguaLArenaTypedNameRank AguaLArenaTypedNameDenotation
 AguaLArenaTypedNamePromotionWF AguaLArenaTypedNameStringBytes
 AguaLArenaNamePromotionMemoCodec AguaLArenaNamePromotionMemoPhysical AguaLArenaNamePromotionMemoSound
 AguaLArenaTypedNamePromotionChecked AguaLArenaTypedNamePromotionSuccess AguaLArenaTypedNamePromotionArm
 AguaLArenaNamePromotionActualContext AguaLArenaNamePromotionActualPost AguaLArenaNamePromotionActual.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNamePromotionActualCorollaries.

Theorem promote_n_actual_success totalFuel : PNOuterCorrect totalFuel.
Proof. exact(proj1(pn_actual_pair totalFuel)). Qed.
Theorem pn_arm_actual_success totalFuel : PNArmCorrect totalFuel.
Proof. exact(proj2(pn_actual_pair totalFuel)). Qed.

Theorem promote_n_actual_empty_success totalFuel hashes p growth st rank h f state values final :
 PNCode p growth -> NPromotionWFAt hashes st rank -> NStoreNumbersFit st -> NStoreStringsValid st ->
 NameStores(nStoreGraph st)(heap state) -> NameStringSlices(heap state) -> PoolOK(heap state) ->
 NamePromotionMemoPhysical(heap state)namePromotionMemoEmpty -> NLive st h ->
 invoke p(exec p totalFuel)"promote_n"[f;encode h]state=Ok(values,final) ->
 exists nextMemo result after afterRank,
 nPromoteChecked hashes(Z.to_nat(U f))namePromotionMemoEmpty st h=Some(nextMemo,result,after) /\
 PNActualPost hashes st rank h state values final nextMemo result after afterRank.
Proof.
 intros Code WF Fits Strings Stores Slices Pool Physical Live Run.
 assert(Context:PNContext hashes st rank namePromotionMemoEmpty(heap state)).
 { constructor;try assumption;apply name_memo_sound_empty. }
 exact(promote_n_actual_success totalFuel hashes p growth st rank namePromotionMemoEmpty h f state values final
  Code Context Live Run).
Qed.

Theorem pn_arm_actual_empty_success totalFuel hashes p growth st rank h f state values final :
 PNCode p growth -> NPromotionWFAt hashes st rank -> NStoreNumbersFit st -> NStoreStringsValid st ->
 NameStores(nStoreGraph st)(heap state) -> NameStringSlices(heap state) -> PoolOK(heap state) ->
 NamePromotionMemoPhysical(heap state)namePromotionMemoEmpty -> NLive st h ->
 invoke p(exec p totalFuel)"pn_arm"[f;encode h]state=Ok(values,final) ->
 exists nextMemo result after afterRank,
 nPromoteArmChecked hashes(Z.to_nat(U f))namePromotionMemoEmpty st h=Some(nextMemo,result,after) /\
 PNActualPost hashes st rank h state values final nextMemo result after afterRank.
Proof.
 intros Code WF Fits Strings Stores Slices Pool Physical Live Run.
 assert(Context:PNContext hashes st rank namePromotionMemoEmpty(heap state)).
 { constructor;try assumption;apply name_memo_sound_empty. }
 exact(pn_arm_actual_success totalFuel hashes p growth st rank namePromotionMemoEmpty h f state values final
  Code Context Live Run).
Qed.

Theorem promote_n_actual_denotes totalFuel hashes p growth st rank memo h f state values final :
 PNCode p growth -> PNContext hashes st rank memo(heap state) -> NLive st h ->
 invoke p(exec p totalFuel)"promote_n"[f;encode h]state=Ok(values,final) ->
 exists nextMemo result after afterRank,
 nPromoteChecked hashes(Z.to_nat(U f))memo st h=Some(nextMemo,result,after) /\
 PNActualPost hashes st rank h state values final nextMemo result after afterRank /\
 exists name,nDenote st h=Some name /\ nDenote after result=Some name.
Proof.
 intros Code Context Live Run.
 destruct(promote_n_actual_success totalFuel hashes p growth st rank memo h f state values final
  Code Context Live Run)as[nextMemo[result[after[afterRank[Computed Post]]]]].
 destruct(n_denote_live st rank h
  (n_promotion_rank hashes st rank(pn_context_wf hashes st rank memo(heap state)Context))Live)
 as[name Meaning].
 exists nextMemo,result,after,afterRank;split;[exact Computed|split;[exact Post|exists name]].
 split;[exact Meaning|].
 rewrite(n_promote_post_meaning hashes st rank h nextMemo result after afterRank
  (pn_actual_semantic hashes st rank h state values final nextMemo result after afterRank Post));exact Meaning.
Qed.

Theorem pn_arm_actual_denotes totalFuel hashes p growth st rank memo h f state values final :
 PNCode p growth -> PNContext hashes st rank memo(heap state) -> NLive st h ->
 invoke p(exec p totalFuel)"pn_arm"[f;encode h]state=Ok(values,final) ->
 exists nextMemo result after afterRank,
 nPromoteArmChecked hashes(Z.to_nat(U f))memo st h=Some(nextMemo,result,after) /\
 PNActualPost hashes st rank h state values final nextMemo result after afterRank /\
 exists name,nDenote st h=Some name /\ nDenote after result=Some name.
Proof.
 intros Code Context Live Run.
 destruct(pn_arm_actual_success totalFuel hashes p growth st rank memo h f state values final
  Code Context Live Run)as[nextMemo[result[after[afterRank[Computed Post]]]]].
 destruct(n_denote_live st rank h
  (n_promotion_rank hashes st rank(pn_context_wf hashes st rank memo(heap state)Context))Live)
 as[name Meaning].
 exists nextMemo,result,after,afterRank;split;[exact Computed|split;[exact Post|exists name]].
 split;[exact Meaning|].
 rewrite(n_promote_post_meaning hashes st rank h nextMemo result after afterRank
  (pn_actual_semantic hashes st rank h state values final nextMemo result after afterRank Post));exact Meaning.
Qed.

Theorem pn_arm_actual_anon_zero totalFuel hashes p growth st rank memo h state values final :
 PNCode p growth -> PNContext hashes st rank memo(heap state) -> nStoreView st h=Some NAnonymous ->
 invoke p(exec p totalFuel)"pn_arm"[W 0;encode h]state=Ok(values,final) ->
 exists nextMemo result after afterRank,
 nPromoteArmFinish hashes memo st NAnonymous=Some(nextMemo,result,after) /\
 PNActualPost hashes st rank h state values final nextMemo result after afterRank.
Proof.
 intros Code Context View Run.
 assert(Live:NLive st h)by(exists NAnonymous;exact View).
 destruct(pn_arm_actual_success totalFuel hashes p growth st rank memo h(W 0)state values final
  Code Context Live Run)as[nextMemo[result[after[afterRank[Computed Post]]]]].
 unfold nPromoteArmChecked in Computed;rewrite View in Computed.
 exists nextMemo,result,after,afterRank;split;assumption.
Qed.

End AguaLArenaNamePromotionActualCorollaries.
Print Assumptions AguaLArenaNamePromotionActualCorollaries.promote_n_actual_success.
Print Assumptions AguaLArenaNamePromotionActualCorollaries.pn_arm_actual_success.
Print Assumptions AguaLArenaNamePromotionActualCorollaries.promote_n_actual_empty_success.
Print Assumptions AguaLArenaNamePromotionActualCorollaries.pn_arm_actual_empty_success.
Print Assumptions AguaLArenaNamePromotionActualCorollaries.promote_n_actual_denotes.
Print Assumptions AguaLArenaNamePromotionActualCorollaries.pn_arm_actual_denotes.
Print Assumptions AguaLArenaNamePromotionActualCorollaries.pn_arm_actual_anon_zero.
