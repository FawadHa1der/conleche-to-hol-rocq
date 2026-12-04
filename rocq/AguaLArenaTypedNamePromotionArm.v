(** F8-B2 source candidate: name the pure arm without changing F6.
    This arm does not probe or bind the original key. Its anonymous case
    permits zero remaining source fuel; other cases use exactly the given
    natural fuel for the existing recursive child computation. No actual
    execution, totality or physical frame is asserted here. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import AguaLArenaHandle AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation AguaLArenaTypedNameRank
 AguaLArenaTypedNameOperations AguaLArenaTypedNameInternAppend
 AguaLArenaTypedNamePromotionWF AguaLArenaTypedNamePersistentOps
 AguaLArenaTypedNameStringBytes AguaLArenaTypedNamePersistentOverlays
 AguaLArenaNamePromotionMemoCodec AguaLArenaNamePromotionMemoSound
 AguaLArenaTypedNamePromotionMeaning AguaLArenaTypedNamePromotionExtension
 AguaLArenaTypedNamePromotionChecked AguaLArenaTypedNamePromotionSuccess.
Import ListNotations AguaLArenaHandle AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation AguaLArenaTypedNameRank
 AguaLArenaTypedNameOperations AguaLArenaTypedNameInternAppend
 AguaLArenaTypedNamePromotionWF AguaLArenaTypedNamePersistentOps
 AguaLArenaTypedNameStringBytes AguaLArenaTypedNamePersistentOverlays
 AguaLArenaNamePromotionMemoCodec AguaLArenaNamePromotionMemoSound
 AguaLArenaTypedNamePromotionMeaning AguaLArenaTypedNamePromotionExtension
 AguaLArenaTypedNamePromotionChecked AguaLArenaTypedNamePromotionSuccess.
Unset Implicit Arguments.
Module AguaLArenaTypedNamePromotionArm.

Definition nPromoteArmFinish hashes memo st view
 : option(NamePromotionMemo*handle NameKind*NStore) :=
 match nPersistentInternChecked hashes st view with
 |Some(result,after)=>Some(memo,result,after)
 |None=>None end.

Definition nPromoteArmChecked hashes fuel memo st h
 : option(NamePromotionMemo*handle NameKind*NStore) :=
 match nStoreView st h with
 |None=>None
 |Some NAnonymous=>nPromoteArmFinish hashes memo st NAnonymous
 |Some(NString parent payload)=>
  match nPromoteChecked hashes fuel memo st parent with
  |Some(nextMemo,promoted,middle)=>nPromoteArmFinish hashes nextMemo middle(NString promoted payload)
  |None=>None end
 |Some(NNumber parent number)=>
  match nPromoteChecked hashes fuel memo st parent with
  |Some(nextMemo,promoted,middle)=>nPromoteArmFinish hashes nextMemo middle(NNumber promoted number)
  |None=>None end
 end.

Theorem n_promote_arm_finish_success hashes memo st view nextMemo result after :
 nPromoteArmFinish hashes memo st view=Some(nextMemo,result,after) ->
 nPersistentInternChecked hashes st view=Some(result,after) /\ nextMemo=memo.
Proof.
 unfold nPromoteArmFinish.
 destruct(nPersistentInternChecked hashes st view)as[[fresh store]|]eqn:Checked;[|discriminate].
 intro Run;injection Run as Memo Handle Store;subst nextMemo result after.
 split;[rewrite ?Checked;reflexivity|reflexivity].
Qed.

Theorem n_promote_succ_arm hashes fuel memo st h :
 nPromoteChecked hashes(Datatypes.S fuel)memo st h=
 if persistent h then Some(memo,h,st) else
 match memo h with
 |Some result=>Some(memo,result,st)
 |None=>match nPromoteArmChecked hashes fuel memo st h with
  |Some(nextMemo,result,after)=>Some(namePromotionMemoBind nextMemo h result,result,after)
  |None=>None end
 end.
Proof.
 unfold nPromoteArmChecked;cbn[nPromoteChecked].
 destruct(persistent h);[reflexivity|].
 destruct(memo h);[reflexivity|].
 destruct(nStoreView st h)as[view|];[destruct view as[|parent payload|parent number]|reflexivity].
 - unfold nPromoteFinish,nPromoteArmFinish.
   destruct(nPersistentInternChecked hashes st NAnonymous)as[[result after]|];reflexivity.
 - destruct(nPromoteChecked hashes fuel memo st parent)as[[[middleMemo promoted]middle]|];[|reflexivity].
   unfold nPromoteFinish,nPromoteArmFinish.
   destruct(nPersistentInternChecked hashes middle(NString promoted payload))as[[result after]|];reflexivity.
 - destruct(nPromoteChecked hashes fuel memo st parent)as[[[middleMemo promoted]middle]|];[|reflexivity].
   unfold nPromoteFinish,nPromoteArmFinish.
   destruct(nPersistentInternChecked hashes middle(NNumber promoted number))as[[result after]|];reflexivity.
Qed.

Theorem n_promote_arm_anon_zero hashes memo st h : nStoreView st h=Some NAnonymous ->
 nPromoteArmChecked hashes O memo st h=nPromoteArmFinish hashes memo st NAnonymous.
Proof. intro View;unfold nPromoteArmChecked;rewrite View;reflexivity. Qed.

Theorem n_promote_arm_checked_success hashes fuel memo st rank h nextMemo result after :
 NPromotionWFAt hashes st rank -> NStoreNumbersFit st -> NStoreStringsValid st ->
 NamePromotionMemoSound st memo -> NLive st h ->
 nPromoteArmChecked hashes fuel memo st h=Some(nextMemo,result,after) ->
 exists afterRank,NPromotionPost hashes st rank h nextMemo result after afterRank.
Proof.
 intros WF Fits Strings Sound Live Run.
 unfold nPromoteArmChecked in Run.
 destruct(nStoreView st h)as[view|]eqn:View;[destruct view as[|parent payload|parent number]|discriminate].
 - destruct(n_promote_arm_finish_success hashes memo st NAnonymous nextMemo result after Run)
           as[Checked Memo];subst nextMemo.
          destruct(n_promotion_anon_view_ok st)as[Valid QueryPersistent].
          destruct(n_promotion_checked_state hashes st rank NAnonymous result after WF Fits Strings
           Valid QueryPersistent I I Checked)
           as[AfterWF[Extension[AfterFits[AfterStrings[ResultPersistent ResultView]]]]].
          assert(ResultLive:NLive after result)by(exists NAnonymous;exact ResultView).
          assert(Meaning:nDenote after result=nDenote st h).
          { apply(n_promotion_rebuilt_anon st after rank(nPersistentInternRank st rank NAnonymous)h result
             (n_promotion_rank hashes st rank WF)
             (n_promotion_rank hashes after(nPersistentInternRank st rank NAnonymous)AfterWF)View ResultView). }
          exists(nPersistentInternRank st rank NAnonymous);constructor;try assumption.
          exact(name_memo_sound_checked hashes st rank NAnonymous result after memo
           (n_promotion_rank hashes st rank WF)Sound Checked).
 - destruct(nPromoteChecked hashes fuel memo st parent)as[[[middleMemo promoted]middle]|]eqn:ChildRun;
           [|discriminate].
          assert(ParentLive:NLive st parent).
          { exact(proj1(n_promotion_children hashes st rank WF h(NString parent payload)View parent(or_introl eq_refl))). }
          destruct(n_promote_checked_success hashes fuel memo st rank parent middleMemo promoted middle WF Fits Strings Sound ParentLive ChildRun)
           as[middleRank[MiddleWF MiddleExtension MiddleFits MiddleStrings MiddleSound PromotedLive PromotedPersistent ParentMeaning]].
          destruct(n_promote_arm_finish_success hashes middleMemo middle(NString promoted payload)nextMemo result after Run)
           as[Checked Memo];subst nextMemo.
          destruct(n_promotion_string_view_ok middle promoted payload PromotedLive PromotedPersistent)
           as[Valid QueryPersistent].
          pose proof(n_store_string_valid st h parent payload Strings View)as PayloadValid.
          destruct(n_promotion_checked_state hashes middle middleRank(NString promoted payload)result after
           MiddleWF MiddleFits MiddleStrings Valid QueryPersistent I PayloadValid Checked)
           as[AfterWF[LastExtension[AfterFits[AfterStrings[ResultPersistent ResultView]]]]].
          set(afterRank:=nPersistentInternRank middle middleRank(NString promoted payload)).
          assert(Extension:NPromotionExtension st rank after afterRank).
          { exact(n_promotion_extension_trans st rank middle middleRank after afterRank MiddleExtension LastExtension). }
          assert(ResultLive:NLive after result)by(exists(NString promoted payload);exact ResultView).
          assert(FinalParentMeaning:nDenote after promoted=nDenote st parent).
          { rewrite(n_promotion_ext_denote middle middleRank after afterRank LastExtension promoted PromotedLive).
            exact ParentMeaning. }
          assert(Meaning:nDenote after result=nDenote st h).
          { exact(n_promotion_rebuilt_string st after rank afterRank h result parent promoted payload
             (n_promotion_rank hashes st rank WF)(n_promotion_rank hashes after afterRank AfterWF)
             View ResultView FinalParentMeaning). }
          exists afterRank;constructor;try assumption.
          exact(name_memo_sound_checked hashes middle middleRank(NString promoted payload)result after middleMemo
           (n_promotion_rank hashes middle middleRank MiddleWF)MiddleSound Checked).
 - destruct(nPromoteChecked hashes fuel memo st parent)as[[[middleMemo promoted]middle]|]eqn:ChildRun;
           [|discriminate].
          assert(ParentLive:NLive st parent).
          { exact(proj1(n_promotion_children hashes st rank WF h(NNumber parent number)View parent(or_introl eq_refl))). }
          destruct(n_promote_checked_success hashes fuel memo st rank parent middleMemo promoted middle WF Fits Strings Sound ParentLive ChildRun)
           as[middleRank[MiddleWF MiddleExtension MiddleFits MiddleStrings MiddleSound PromotedLive PromotedPersistent ParentMeaning]].
          destruct(n_promote_arm_finish_success hashes middleMemo middle(NNumber promoted number)nextMemo result after Run)
           as[Checked Memo];subst nextMemo.
          destruct(n_promotion_number_view_ok middle promoted number PromotedLive PromotedPersistent)
           as[Valid QueryPersistent].
          pose proof(n_store_number_fits st h parent number Fits View)as NumberFits.
          destruct(n_promotion_checked_state hashes middle middleRank(NNumber promoted number)result after
           MiddleWF MiddleFits MiddleStrings Valid QueryPersistent NumberFits I Checked)
           as[AfterWF[LastExtension[AfterFits[AfterStrings[ResultPersistent ResultView]]]]].
          set(afterRank:=nPersistentInternRank middle middleRank(NNumber promoted number)).
          assert(Extension:NPromotionExtension st rank after afterRank).
          { exact(n_promotion_extension_trans st rank middle middleRank after afterRank MiddleExtension LastExtension). }
          assert(ResultLive:NLive after result)by(exists(NNumber promoted number);exact ResultView).
          assert(FinalParentMeaning:nDenote after promoted=nDenote st parent).
          { rewrite(n_promotion_ext_denote middle middleRank after afterRank LastExtension promoted PromotedLive).
            exact ParentMeaning. }
          assert(Meaning:nDenote after result=nDenote st h).
          { exact(n_promotion_rebuilt_number st after rank afterRank h result parent promoted number
             (n_promotion_rank hashes st rank WF)(n_promotion_rank hashes after afterRank AfterWF)
             View ResultView FinalParentMeaning). }
          exists afterRank;constructor;try assumption.
          exact(name_memo_sound_checked hashes middle middleRank(NNumber promoted number)result after middleMemo
           (n_promotion_rank hashes middle middleRank MiddleWF)MiddleSound Checked).
Qed.

End AguaLArenaTypedNamePromotionArm.
Print Assumptions AguaLArenaTypedNamePromotionArm.n_promote_arm_finish_success.
Print Assumptions AguaLArenaTypedNamePromotionArm.n_promote_succ_arm.
Print Assumptions AguaLArenaTypedNamePromotionArm.n_promote_arm_anon_zero.
Print Assumptions AguaLArenaTypedNamePromotionArm.n_promote_arm_checked_success.
