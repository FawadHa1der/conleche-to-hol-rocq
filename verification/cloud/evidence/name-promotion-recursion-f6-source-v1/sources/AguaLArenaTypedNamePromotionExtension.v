(** F6 source-only transport across concrete successful persistent steps.
    The rank of every old live node is retained, including scratch nodes.
    Canonical meanings use the existing rank/fuel transport, never equality
    of changed node-count fuels. This relation is a proved intermediate
    result; it is not a public recursive-execution premise. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import AguaLArenaHandle AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation AguaLArenaTypedNameRank
 AguaLArenaTypedNameOperations AguaLArenaTypedNameInternAppend
 AguaLArenaTypedNamePromotionWF AguaLArenaTypedNamePersistentOps
 AguaLArenaTypedNamePersistentWF AguaLArenaTypedNamePersistentDenotation
 AguaLArenaTypedNameStringBytes AguaLArenaTypedNamePersistentOverlays.
Import ListNotations AguaLArenaHandle AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation AguaLArenaTypedNameRank
 AguaLArenaTypedNameOperations AguaLArenaTypedNameInternAppend
 AguaLArenaTypedNamePromotionWF AguaLArenaTypedNamePersistentOps
 AguaLArenaTypedNamePersistentWF AguaLArenaTypedNamePersistentDenotation
 AguaLArenaTypedNameStringBytes AguaLArenaTypedNamePersistentOverlays.
Unset Implicit Arguments.
Module AguaLArenaTypedNamePromotionExtension.

Record NPromotionExtension (before:NStore)(beforeRank:handle NameKind->nat)
 (after:NStore)(afterRank:handle NameKind->nat) : Prop := {
 n_promotion_ext_view:forall h view,nStoreView before h=Some view -> nStoreView after h=Some view;
 n_promotion_ext_derived:forall h,NLive before h -> nStoreDerived after h=nStoreDerived before h;
 n_promotion_ext_scratch:nScr after=nScr before;
 n_promotion_ext_flag:nScratchOn after=nScratchOn before;
 n_promotion_ext_rank:forall h,NLive before h -> afterRank h=beforeRank h;
 n_promotion_ext_aux:forall fuel h,NLive before h -> nDenoteAux after fuel h=nDenoteAux before fuel h;
 n_promotion_ext_denote:forall h,NLive before h -> nDenote after h=nDenote before h
}.

Theorem n_promotion_extension_refl st rank : NPromotionExtension st rank st rank.
Proof. constructor;intros;try assumption;reflexivity. Qed.

Theorem n_promotion_extension_live before beforeRank after afterRank :
 NPromotionExtension before beforeRank after afterRank ->
 forall h,NLive before h -> NLive after h.
Proof.
 intros Extension h[view View];exists view.
 exact(n_promotion_ext_view before beforeRank after afterRank Extension h view View).
Qed.

Theorem n_promotion_extension_trans first firstRank middle middleRank last lastRank :
 NPromotionExtension first firstRank middle middleRank ->
 NPromotionExtension middle middleRank last lastRank ->
 NPromotionExtension first firstRank last lastRank.
Proof.
 intros First Last;constructor.
 - intros h view View;apply(n_promotion_ext_view middle middleRank last lastRank Last h view).
   exact(n_promotion_ext_view first firstRank middle middleRank First h view View).
 - intros h Live;rewrite(n_promotion_ext_derived middle middleRank last lastRank Last h
    (n_promotion_extension_live first firstRank middle middleRank First h Live)).
   exact(n_promotion_ext_derived first firstRank middle middleRank First h Live).
 - rewrite(n_promotion_ext_scratch middle middleRank last lastRank Last).
   exact(n_promotion_ext_scratch first firstRank middle middleRank First).
 - rewrite(n_promotion_ext_flag middle middleRank last lastRank Last).
   exact(n_promotion_ext_flag first firstRank middle middleRank First).
 - intros h Live;rewrite(n_promotion_ext_rank middle middleRank last lastRank Last h
    (n_promotion_extension_live first firstRank middle middleRank First h Live)).
   exact(n_promotion_ext_rank first firstRank middle middleRank First h Live).
 - intros fuel h Live;rewrite(n_promotion_ext_aux middle middleRank last lastRank Last fuel h
    (n_promotion_extension_live first firstRank middle middleRank First h Live)).
   exact(n_promotion_ext_aux first firstRank middle middleRank First fuel h Live).
 - intros h Live;rewrite(n_promotion_ext_denote middle middleRank last lastRank Last h
    (n_promotion_extension_live first firstRank middle middleRank First h Live)).
   exact(n_promotion_ext_denote first firstRank middle middleRank First h Live).
Qed.

Theorem n_promotion_checked_extension hashes st rank view result after :
 NPromotionWFAt hashes st rank -> NViewOK st view -> NViewPersistent view ->
 nPersistentInternChecked hashes st view=Some(result,after) ->
 NPromotionWFAt hashes after(nPersistentInternRank st rank view) /\
 NPromotionExtension st rank after(nPersistentInternRank st rank view) /\
 persistent result=true /\ nStoreView after result=Some view.
Proof.
 intros WF Valid Persistent Checked.
 destruct(n_persistent_checked_spec hashes st rank view result after WF Valid Persistent Checked)
  as[AfterWF[ResultPersistent[ResultView[Derived[Scratch[Flag[Views OldDerived]]]]]]].
 split;[exact AfterWF|split;[|split;assumption]].
 constructor.
 - exact Views.
 - exact OldDerived.
 - exact Scratch.
 - exact Flag.
 - intros h Live;exact(n_persistent_checked_rank_old hashes st rank view result after h Checked Live).
 - exact(n_persistent_checked_denote_aux_old hashes st rank view result after
    (n_promotion_rank hashes st rank WF)Checked).
 - exact(n_persistent_checked_denote_old hashes st rank view result after
    (n_promotion_rank hashes st rank WF)Checked).
Qed.

Theorem n_promotion_checked_state hashes st rank view result after :
 NPromotionWFAt hashes st rank -> NStoreNumbersFit st -> NStoreStringsValid st ->
 NViewOK st view -> NViewPersistent view -> NViewNumbersFit view -> NViewStringsValid view ->
 nPersistentInternChecked hashes st view=Some(result,after) ->
 NPromotionWFAt hashes after(nPersistentInternRank st rank view) /\
 NPromotionExtension st rank after(nPersistentInternRank st rank view) /\
 NStoreNumbersFit after /\ NStoreStringsValid after /\
 persistent result=true /\ nStoreView after result=Some view.
Proof.
 intros WF Fits Strings Valid Persistent ViewFits ViewStrings Checked.
 destruct(n_promotion_checked_extension hashes st rank view result after WF Valid Persistent Checked)
  as[AfterWF[Extension[ResultPersistent ResultView]]].
 destruct(n_persistent_checked_overlays hashes st view result after Fits Strings
  (fun _=>conj ViewFits ViewStrings)Checked)as[AfterFits AfterStrings].
 split;[exact AfterWF|split;[exact Extension|split;[exact AfterFits|]]].
 split;[exact AfterStrings|split;assumption].
Qed.

End AguaLArenaTypedNamePromotionExtension.
Print Assumptions AguaLArenaTypedNamePromotionExtension.n_promotion_extension_refl.
Print Assumptions AguaLArenaTypedNamePromotionExtension.n_promotion_extension_live.
Print Assumptions AguaLArenaTypedNamePromotionExtension.n_promotion_extension_trans.
Print Assumptions AguaLArenaTypedNamePromotionExtension.n_promotion_checked_extension.
Print Assumptions AguaLArenaTypedNamePromotionExtension.n_promotion_checked_state.
