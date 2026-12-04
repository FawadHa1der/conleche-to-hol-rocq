(** F6 source-only composition helpers for rebuilt name nodes.
    Canonical meanings, not immediate views or parent-handle identities,
    are compared. The two stores carry their own explicit structural ranks.
    Parent equality is a local mathematical input to these helpers; the
    checked recursion theorem must derive it by induction and old-live
    transport. No execution, totality, final-store or fuel theorem is claimed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax AguaLArenaHandle
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameDenotation
 AguaLArenaTypedNameRank AguaLArenaTypedNameInternAppend
 AguaLArenaTypedNamePersistentOps.
Import ListNotations AguaLArenaHandle AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameDenotation AguaLArenaTypedNameRank
 AguaLArenaTypedNameInternAppend AguaLArenaTypedNamePersistentOps.
Unset Implicit Arguments.
Module AguaLArenaTypedNamePromotionMeaning.

Theorem n_promotion_anon_view_ok st :
 NViewOK st NAnonymous /\ NViewPersistent NAnonymous.
Proof.
 split;intros child Child;cbn[nChildren]in Child;contradiction.
Qed.

Theorem n_promotion_string_view_ok st parent payload :
 NLive st parent -> persistent parent=true ->
 NViewOK st(NString parent payload) /\ NViewPersistent(NString parent payload).
Proof.
 intros Live Persistent;split.
 - intros child Child;cbn[nChildren]in Child.
   destruct Child as[Same|Impossible];[subst child;exact Live|contradiction].
 - intros child Child;cbn[nChildren]in Child.
   destruct Child as[Same|Impossible];[subst child;exact Persistent|contradiction].
Qed.

Theorem n_promotion_number_view_ok st parent number :
 NLive st parent -> persistent parent=true ->
 NViewOK st(NNumber parent number) /\ NViewPersistent(NNumber parent number).
Proof.
 intros Live Persistent;split.
 - intros child Child;cbn[nChildren]in Child.
   destruct Child as[Same|Impossible];[subst child;exact Live|contradiction].
 - intros child Child;cbn[nChildren]in Child.
   destruct Child as[Same|Impossible];[subst child;exact Persistent|contradiction].
Qed.

Theorem n_promotion_rebuilt_anon before after beforeRank afterRank original returned :
 NRankAt before beforeRank -> NRankAt after afterRank ->
 nStoreView before original=Some NAnonymous ->
 nStoreView after returned=Some NAnonymous ->
 nDenote after returned=nDenote before original.
Proof.
 intros Before After Old New.
 rewrite(n_denote_unfold after afterRank returned NAnonymous After New),
  (n_denote_unfold before beforeRank original NAnonymous Before Old).
 reflexivity.
Qed.

Theorem n_promotion_rebuilt_string before after beforeRank afterRank original returned
 parent promoted payload :
 NRankAt before beforeRank -> NRankAt after afterRank ->
 nStoreView before original=Some(NString parent payload) ->
 nStoreView after returned=Some(NString promoted payload) ->
 nDenote after promoted=nDenote before parent ->
 nDenote after returned=nDenote before original.
Proof.
 intros Before After Old New Parent.
 rewrite(n_denote_unfold after afterRank returned(NString promoted payload)After New),
  (n_denote_unfold before beforeRank original(NString parent payload)Before Old).
 cbn[nDenoteView];rewrite Parent;reflexivity.
Qed.

Theorem n_promotion_rebuilt_number before after beforeRank afterRank original returned
 parent promoted number :
 NRankAt before beforeRank -> NRankAt after afterRank ->
 nStoreView before original=Some(NNumber parent number) ->
 nStoreView after returned=Some(NNumber promoted number) ->
 nDenote after promoted=nDenote before parent ->
 nDenote after returned=nDenote before original.
Proof.
 intros Before After Old New Parent.
 rewrite(n_denote_unfold after afterRank returned(NNumber promoted number)After New),
  (n_denote_unfold before beforeRank original(NNumber parent number)Before Old).
 cbn[nDenoteView];rewrite Parent;reflexivity.
Qed.

End AguaLArenaTypedNamePromotionMeaning.
Print Assumptions AguaLArenaTypedNamePromotionMeaning.n_promotion_anon_view_ok.
Print Assumptions AguaLArenaTypedNamePromotionMeaning.n_promotion_string_view_ok.
Print Assumptions AguaLArenaTypedNamePromotionMeaning.n_promotion_number_view_ok.
Print Assumptions AguaLArenaTypedNamePromotionMeaning.n_promotion_rebuilt_anon.
Print Assumptions AguaLArenaTypedNamePromotionMeaning.n_promotion_rebuilt_string.
Print Assumptions AguaLArenaTypedNamePromotionMeaning.n_promotion_rebuilt_number.
