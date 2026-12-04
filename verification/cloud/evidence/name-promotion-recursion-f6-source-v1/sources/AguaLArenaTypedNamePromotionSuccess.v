(** F6 source-only successful typed recursion. Every recursive child result
    is constructed by induction on the computation's natural fuel. Rank is
    threaded existentially through the exact checked persistent operations.
    Memo adequacy is an explicit INITIAL invariant; no recursive endpoint,
    post-state frame, same-parent identity or rebuilt-view equality is a
    hypothesis of the public theorem. This is not an actual L-call theorem. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import AguaLArenaHandle AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation AguaLArenaTypedNameRank
 AguaLArenaTypedNameOperations AguaLArenaTypedNameInternAppend
 AguaLArenaTypedNamePromotionWF AguaLArenaTypedNamePersistentOps
 AguaLArenaTypedNameStringBytes AguaLArenaTypedNamePersistentOverlays
 AguaLArenaNamePromotionMemoCodec AguaLArenaNamePromotionMemoSound
 AguaLArenaTypedNamePromotionMeaning AguaLArenaTypedNamePromotionExtension
 AguaLArenaTypedNamePromotionChecked.
Import ListNotations AguaLArenaHandle AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation AguaLArenaTypedNameRank
 AguaLArenaTypedNameOperations AguaLArenaTypedNameInternAppend
 AguaLArenaTypedNamePromotionWF AguaLArenaTypedNamePersistentOps
 AguaLArenaTypedNameStringBytes AguaLArenaTypedNamePersistentOverlays
 AguaLArenaNamePromotionMemoCodec AguaLArenaNamePromotionMemoSound
 AguaLArenaTypedNamePromotionMeaning AguaLArenaTypedNamePromotionExtension
 AguaLArenaTypedNamePromotionChecked.
Unset Implicit Arguments.
Module AguaLArenaTypedNamePromotionSuccess.

Record NPromotionPost hashes (before:NStore)(beforeRank:handle NameKind->nat)
 (original:handle NameKind)(memo:NamePromotionMemo)(result:handle NameKind)
 (after:NStore)(afterRank:handle NameKind->nat) : Prop := {
 n_promote_post_wf:NPromotionWFAt hashes after afterRank;
 n_promote_post_extension:NPromotionExtension before beforeRank after afterRank;
 n_promote_post_numbers:NStoreNumbersFit after;
 n_promote_post_strings:NStoreStringsValid after;
 n_promote_post_memo:NamePromotionMemoSound after memo;
 n_promote_post_live:NLive after result;
 n_promote_post_persistent:persistent result=true;
 n_promote_post_meaning:nDenote after result=nDenote before original
}.

Theorem n_promote_checked_success hashes fuel :
 forall memo st rank h nextMemo result after,
 NPromotionWFAt hashes st rank -> NStoreNumbersFit st -> NStoreStringsValid st ->
 NamePromotionMemoSound st memo -> NLive st h ->
 nPromoteChecked hashes fuel memo st h=Some(nextMemo,result,after) ->
 exists afterRank,NPromotionPost hashes st rank h nextMemo result after afterRank.
Proof.
 induction fuel as[|fuel IH];intros memo st rank h nextMemo result after WF Fits Strings Sound Live Run.
 - discriminate Run.
 - cbn[nPromoteChecked]in Run;destruct(persistent h)eqn:Persistent.
   + injection Run as Memo Handle Store;subst nextMemo result after.
     exists rank;constructor;try assumption;[apply n_promotion_extension_refl|reflexivity].
   + destruct(memo h)as[found|]eqn:Hit.
     * injection Run as Memo Handle Store;subst nextMemo result after.
       destruct(name_memo_sound_hit st memo h found Sound Hit)as[KeyLive[ResultLive[ResultPersistent Meaning]]].
       exists rank;constructor;try assumption;apply n_promotion_extension_refl.
     * destruct(nStoreView st h)as[view|]eqn:View;[destruct view as[|parent payload|parent number]|discriminate].
       -- destruct(n_promote_finish_success hashes memo st h NAnonymous nextMemo result after Run)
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
          assert(Entry:NamePromotionMemoEntry after h result).
          { split;[exact(n_promotion_extension_live st rank after(nPersistentInternRank st rank NAnonymous)Extension h Live)|].
            split;[exact ResultLive|split;[exact ResultPersistent|]].
            rewrite(n_promotion_ext_denote st rank after(nPersistentInternRank st rank NAnonymous)Extension h Live).
            exact Meaning. }
          exists(nPersistentInternRank st rank NAnonymous);constructor;try assumption.
          apply name_memo_sound_bind;[|exact Entry].
          exact(name_memo_sound_checked hashes st rank NAnonymous result after memo
           (n_promotion_rank hashes st rank WF)Sound Checked).
       -- destruct(nPromoteChecked hashes fuel memo st parent)as[[[middleMemo promoted]middle]|]eqn:ChildRun;
           [|discriminate].
          assert(ParentLive:NLive st parent).
          { exact(proj1(n_promotion_children hashes st rank WF h(NString parent payload)View parent(or_introl eq_refl))). }
          destruct(IH memo st rank parent middleMemo promoted middle WF Fits Strings Sound ParentLive ChildRun)
           as[middleRank[MiddleWF MiddleExtension MiddleFits MiddleStrings MiddleSound PromotedLive PromotedPersistent ParentMeaning]].
          destruct(n_promote_finish_success hashes middleMemo middle h(NString promoted payload)nextMemo result after Run)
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
          assert(Entry:NamePromotionMemoEntry after h result).
          { split;[exact(n_promotion_extension_live st rank after afterRank Extension h Live)|].
            split;[exact ResultLive|split;[exact ResultPersistent|]].
            rewrite(n_promotion_ext_denote st rank after afterRank Extension h Live);exact Meaning. }
          exists afterRank;constructor;try assumption.
          apply name_memo_sound_bind;[|exact Entry].
          exact(name_memo_sound_checked hashes middle middleRank(NString promoted payload)result after middleMemo
           (n_promotion_rank hashes middle middleRank MiddleWF)MiddleSound Checked).
       -- destruct(nPromoteChecked hashes fuel memo st parent)as[[[middleMemo promoted]middle]|]eqn:ChildRun;
           [|discriminate].
          assert(ParentLive:NLive st parent).
          { exact(proj1(n_promotion_children hashes st rank WF h(NNumber parent number)View parent(or_introl eq_refl))). }
          destruct(IH memo st rank parent middleMemo promoted middle WF Fits Strings Sound ParentLive ChildRun)
           as[middleRank[MiddleWF MiddleExtension MiddleFits MiddleStrings MiddleSound PromotedLive PromotedPersistent ParentMeaning]].
          destruct(n_promote_finish_success hashes middleMemo middle h(NNumber promoted number)nextMemo result after Run)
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
          assert(Entry:NamePromotionMemoEntry after h result).
          { split;[exact(n_promotion_extension_live st rank after afterRank Extension h Live)|].
            split;[exact ResultLive|split;[exact ResultPersistent|]].
            rewrite(n_promotion_ext_denote st rank after afterRank Extension h Live);exact Meaning. }
          exists afterRank;constructor;try assumption.
          apply name_memo_sound_bind;[|exact Entry].
          exact(name_memo_sound_checked hashes middle middleRank(NNumber promoted number)result after middleMemo
           (n_promotion_rank hashes middle middleRank MiddleWF)MiddleSound Checked).
Qed.

Theorem n_promote_checked_empty_success hashes fuel st rank h nextMemo result after :
 NPromotionWFAt hashes st rank -> NStoreNumbersFit st -> NStoreStringsValid st -> NLive st h ->
 nPromoteChecked hashes fuel namePromotionMemoEmpty st h=Some(nextMemo,result,after) ->
 exists afterRank,NPromotionPost hashes st rank h nextMemo result after afterRank.
Proof.
 intros WF Fits Strings Live Run.
 exact(n_promote_checked_success hashes fuel namePromotionMemoEmpty st rank h nextMemo result after
  WF Fits Strings(name_memo_sound_empty st)Live Run).
Qed.

Theorem n_promote_checked_denotes hashes fuel memo st rank h nextMemo result after :
 NPromotionWFAt hashes st rank -> NStoreNumbersFit st -> NStoreStringsValid st ->
 NamePromotionMemoSound st memo -> NLive st h ->
 nPromoteChecked hashes fuel memo st h=Some(nextMemo,result,after) ->
 exists name,nDenote st h=Some name /\ nDenote after result=Some name.
Proof.
 intros WF Fits Strings Sound Live Run.
 destruct(n_promote_checked_success hashes fuel memo st rank h nextMemo result after
  WF Fits Strings Sound Live Run)as[afterRank Post].
 destruct(n_denote_live st rank h(n_promotion_rank hashes st rank WF)Live)as[name Meaning].
 exists name;split;[exact Meaning|].
 rewrite(n_promote_post_meaning hashes st rank h nextMemo result after afterRank Post);exact Meaning.
Qed.

End AguaLArenaTypedNamePromotionSuccess.
Print Assumptions AguaLArenaTypedNamePromotionSuccess.n_promote_checked_success.
Print Assumptions AguaLArenaTypedNamePromotionSuccess.n_promote_checked_empty_success.
Print Assumptions AguaLArenaTypedNamePromotionSuccess.n_promote_checked_denotes.
