(** F8-B4 source candidate: explicit initial context and actual interner
    context preservation. The eight context fields and 23 code clauses are
    transparent; no recursive callback, chosen result or final frame is an
    input. All successor stores and frames come from the frozen B1 actual
    success companions. No recursive execution or F9 reset is claimed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLCoreGrowth AguaLArenaMemory
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots AguaLArenaStoreReflag
 AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaNameStringSlices
 AguaLArenaPool AguaLArenaPoolGrow0 AguaLTypedNameStringQuery
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameRank
 AguaLArenaTypedNameOperations AguaLArenaTypedNameIntern AguaLArenaTypedNamePromotionWF
 AguaLArenaTypedNamePersistentOps AguaLArenaNameReflag AguaLArenaWordInternModel
 AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
 AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode
 AguaLArenaStringReadCode AguaLArenaStringFindCode AguaLArenaStringPushCode AguaLArenaStringInternCode
 AguaLArenaProtectedObservations AguaLArenaProtectedMemos AguaLTypedNameStringInternActual
 AguaLArenaNameStringPromotionBracket AguaLArenaNameStringPromotionPreparation
 AguaLArenaPersistentAnonPromotion AguaLArenaPersistentNumberPromotion AguaLArenaPersistentStringPromotion
 AguaLArenaNamePromotionMemoCodec AguaLArenaNamePromotionMemoPhysical AguaLArenaNamePromotionMemoFrames
 AguaLArenaTypedNameStringBytes AguaLArenaTypedNameNumberKeys AguaLTypedNameNumberInternModel
 AguaLArenaTypedNamePersistentOverlays AguaLArenaTypedNamePromotionMeaning
 AguaLArenaTypedNamePromotionExtension AguaLArenaNamePromotionMemoSound
 AguaLArenaNamePromotionInternerMemo
 AguaCheckerSourcePart040 AguaCheckerSourcePart041 AguaCheckerSourcePart042.
Import ListNotations X64Words AguaL AguaLCoreGrowth AguaLArenaMemory
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots AguaLArenaStoreReflag
 AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaNameStringSlices
 AguaLArenaPool AguaLArenaPoolGrow0 AguaLTypedNameStringQuery
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameRank
 AguaLArenaTypedNameOperations AguaLArenaTypedNameIntern AguaLArenaTypedNamePromotionWF
 AguaLArenaTypedNamePersistentOps AguaLArenaNameReflag AguaLArenaWordInternModel
 AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
 AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode
 AguaLArenaStringReadCode AguaLArenaStringFindCode AguaLArenaStringPushCode AguaLArenaStringInternCode
 AguaLArenaProtectedObservations AguaLArenaProtectedMemos AguaLTypedNameStringInternActual
 AguaLArenaNameStringPromotionBracket AguaLArenaNameStringPromotionPreparation
 AguaLArenaPersistentAnonPromotion AguaLArenaPersistentNumberPromotion AguaLArenaPersistentStringPromotion
 AguaLArenaNamePromotionMemoCodec AguaLArenaNamePromotionMemoPhysical AguaLArenaNamePromotionMemoFrames
 AguaLArenaTypedNameStringBytes AguaLArenaTypedNameNumberKeys AguaLTypedNameNumberInternModel
 AguaLArenaTypedNamePersistentOverlays AguaLArenaTypedNamePromotionMeaning
 AguaLArenaTypedNamePromotionExtension AguaLArenaNamePromotionMemoSound
 AguaLArenaNamePromotionInternerMemo.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNamePromotionActualContext.
Local Opaque word byte U W set64.

Record PNContext hashes st rank memo m : Prop := {
 pn_context_wf:NPromotionWFAt hashes st rank;
 pn_context_numbers:NStoreNumbersFit st;
 pn_context_strings:NStoreStringsValid st;
 pn_context_stores:NameStores(nStoreGraph st)m;
 pn_context_slices:NameStringSlices m;
 pn_context_pool:PoolOK m;
 pn_context_physical:NamePromotionMemoPhysical m memo;
 pn_context_sound:NamePromotionMemoSound st memo
}.

Record PNCode p growth : Prop := {
 pn_code_outer:lookup p "promote_n"=Some AguaCheckerSourceFn1347;
 pn_code_arm:lookup p "pn_arm"=Some AguaCheckerSourceFn1307;
 pn_code_find:lookup p "pn_find"=Some AguaCheckerSourceFn1310;
 pn_code_put:lookup p "pn_put"=Some AguaCheckerSourceFn1311;
 pn_code_anon:lookup p "pi_nanon"=Some AguaCheckerSourceFn1280;
 pn_code_number:lookup p "pi_nnum"=Some AguaCheckerSourceFn1281;
 pn_code_string:lookup p "pi_nstr"=Some AguaCheckerSourceFn1282;
 pn_code_copy:lookup p "pool_copy0"=Some AguaCheckerSourceFn1314;
 pn_code_alloc:lookup p "pool_alloc0"=Some AguaCheckerSourceFn1312;
 pn_code_anon_find:lookup p "nanon_find"=Some(exactNullaryFind 34);
 pn_code_anon_push:lookup p "nanon_push"=Some(exactNullaryPush 33 34(W 34)growth);
 pn_code_anon_intern:lookup p "intern_nanon"=Some(exactNullaryIntern "nanon_find" "nanon_push");
 pn_code_number_find:lookup p "nnum_find"=Some exactNumberFind;
 pn_code_number_push:lookup p "nnum_push"=Some completeNumberPush;
 pn_code_number_intern:lookup p "intern_nnum"=Some(exactNumberIntern "nnum_find" "nnum_push"(W 134217728)(W 2281701376));
 pn_code_hash:lookup p "lit_hash"=Some exactLitHash;
 pn_code_equal:lookup p "limbs_eq"=Some exactLimbsEq;
 pn_code_match:lookup p "nstr_match"=Some(exactNameStringMatch "limbs_eq");
 pn_code_string_find:lookup p "nstr_find"=Some(exactStringFind "nstr_match");
 pn_code_string_push:lookup p "nstr_push"=Some completeStringPush;
 pn_code_string_intern:lookup p "intern_nstr"=Some(exactStringIntern "lit_hash" "nstr_find" "nstr_push"(W 67108864)(W 2214592512));
 pn_code_number_bases:WordBases(constructorSchema CNum)(W 134217728)(W 2281701376);
 pn_code_string_bases:WordBases(constructorSchema CStr)(W 67108864)(W 2214592512)
}.

Record PNInternerPost hashes st rank memo view state values final result after : Prop := {
 pn_interner_values:values=[encode result];
 pn_interner_locals:locals final=locals state;
 pn_interner_checked:nPersistentInternChecked hashes st view=Some(result,after);
 pn_interner_context:PNContext hashes after(nPersistentInternRank st rank view)memo(heap final);
 pn_interner_extension:NPromotionExtension st rank after(nPersistentInternRank st rank view);
 pn_interner_persistent:persistent result=true;
 pn_interner_view:nStoreView after result=Some view;
 pn_interner_keep:PoolSlKeep(heap state)(heap final);
 pn_interner_flag:scratchFlag(heap final)=scratchFlag(heap state)
}.

Theorem pn_anon_context_success hashes st rank memo p growth totalFuel state values final :
 PNCode p growth -> PNContext hashes st rank memo(heap state) ->
 invoke p(exec p totalFuel)"pi_nanon"[]state=Ok(values,final) ->
 exists result after,PNInternerPost hashes st rank memo NAnonymous state values final result after.
Proof.
 intros Code Context Run.
 destruct Code as[Outer Arm FindMemo PutMemo Anon Num Str Copy Alloc AnonFind AnonPush AnonIntern
  NumFind NumPush NumIntern Hash Eq Match StrFind StrPush StrIntern NumBases StrBases].
 destruct Context as[WF Fits Strings Stores Slices Pool Physical Sound].
 destruct(pi_nanon_persistent_memo_success hashes st rank memo p totalFuel state values final growth
  WF Stores Slices Pool Physical Anon AnonFind AnonPush AnonIntern Run)
 as[result[after[fuel[saved[offAfter[interAfter[Post[MemoFrame PhysicalAfter]]]]]]]].
 pose proof(@persistent_anon_values hashes st rank p totalFuel state values final
  result after fuel saved offAfter interAfter Post)as Values.
 pose proof(@persistent_anon_locals hashes st rank p totalFuel state values final
  result after fuel saved offAfter interAfter Post)as Locals.
 pose proof(@persistent_anon_checked hashes st rank p totalFuel state values final
  result after fuel saved offAfter interAfter Post)as Checked.
 pose proof(@persistent_anon_stores hashes st rank p totalFuel state values final
  result after fuel saved offAfter interAfter Post)as StoresAfter.
 pose proof(@persistent_anon_slices hashes st rank p totalFuel state values final
  result after fuel saved offAfter interAfter Post)as SlicesAfter.
 pose proof(@persistent_anon_pool hashes st rank p totalFuel state values final
  result after fuel saved offAfter interAfter Post)as PoolAfter.
 pose proof(@persistent_anon_keep hashes st rank p totalFuel state values final
  result after fuel saved offAfter interAfter Post)as Keep.
 pose proof(@persistent_anon_saved_flag hashes st rank p totalFuel state values final
  result after fuel saved offAfter interAfter Post)as SavedFlag.
 destruct(n_promotion_anon_view_ok st)as[ViewValid ViewPersistent].
 destruct(n_promotion_checked_state hashes st rank NAnonymous result after WF Fits Strings
  ViewValid ViewPersistent I I Checked)
 as[AfterWF[Extension[AfterFits[AfterStrings[ResultPersistent ResultView]]]]].
 assert(SoundAfter:NamePromotionMemoSound after memo).
 { exact(name_memo_sound_checked hashes st rank NAnonymous result after memo
    (n_promotion_rank hashes st rank WF)Sound Checked). }
 assert(ContextAfter:PNContext hashes after(nPersistentInternRank st rank NAnonymous)memo(heap final)).
 { constructor;assumption. }
 assert(Flag:scratchFlag(heap final)=scratchFlag(heap state)).
 { destruct SavedFlag as[Restored Saved];rewrite Restored;exact Saved. }
 exists result,after;constructor;assumption.
Qed.

Theorem pn_number_context_success hashes st rank memo parent num p growth totalFuel state values final :
 PNCode p growth -> PNContext hashes st rank memo(heap state) ->
 NLive st parent -> persistent parent=true ->
 invoke p(exec p totalFuel)"pi_nnum"[encode parent;num]state=Ok(values,final) ->
 exists result after,PNInternerPost hashes st rank memo(numberQuery parent num)state values final result after.
Proof.
 intros Code Context ParentLive ParentPersistent Run.
 destruct Code as[Outer Arm FindMemo PutMemo Anon Num Str Copy Alloc AnonFind AnonPush AnonIntern
  NumFind NumPush NumIntern Hash Eq Match StrFind StrPush StrIntern NumBases StrBases].
 destruct Context as[WF Fits Strings Stores Slices Pool Physical Sound].
 destruct(pi_nnum_persistent_memo_success hashes st rank memo parent num p totalFuel state values final
  WF Fits ParentLive ParentPersistent Stores Slices Pool Physical Num NumBases NumFind NumPush NumIntern Run)
 as[result[after[fuel[saved[offAfter[interAfter[Post[MemoFrame PhysicalAfter]]]]]]]].
 pose proof(@persistent_number_values hashes st rank p totalFuel state parent num values final
  result after fuel saved offAfter interAfter Post)as Values.
 pose proof(@persistent_number_locals hashes st rank p totalFuel state parent num values final
  result after fuel saved offAfter interAfter Post)as Locals.
 pose proof(@persistent_number_checked hashes st rank p totalFuel state parent num values final
  result after fuel saved offAfter interAfter Post)as Checked.
 pose proof(@persistent_number_stores hashes st rank p totalFuel state parent num values final
  result after fuel saved offAfter interAfter Post)as StoresAfter.
 pose proof(@persistent_number_slices hashes st rank p totalFuel state parent num values final
  result after fuel saved offAfter interAfter Post)as SlicesAfter.
 pose proof(@persistent_number_pool hashes st rank p totalFuel state parent num values final
  result after fuel saved offAfter interAfter Post)as PoolAfter.
 pose proof(@persistent_number_keep hashes st rank p totalFuel state parent num values final
  result after fuel saved offAfter interAfter Post)as Keep.
 pose proof(@persistent_number_saved_flag hashes st rank p totalFuel state parent num values final
  result after fuel saved offAfter interAfter Post)as SavedFlag.
 destruct(n_promotion_number_view_ok st parent(Z.to_nat(U num))ParentLive ParentPersistent)
  as[ViewValid ViewPersistent].
 destruct(n_promotion_checked_state hashes st rank (numberQuery parent num) result after WF Fits Strings
  ViewValid ViewPersistent (word_number_fits num) I Checked)
 as[AfterWF[Extension[AfterFits[AfterStrings[ResultPersistent ResultView]]]]].
 assert(SoundAfter:NamePromotionMemoSound after memo).
 { exact(name_memo_sound_checked hashes st rank (numberQuery parent num) result after memo
    (n_promotion_rank hashes st rank WF)Sound Checked). }
 assert(ContextAfter:PNContext hashes after(nPersistentInternRank st rank (numberQuery parent num))memo(heap final)).
 { constructor;assumption. }
 assert(Flag:scratchFlag(heap final)=scratchFlag(heap state)).
 { destruct SavedFlag as[Restored Saved];rewrite Restored;exact Saved. }
 exists result,after;constructor;assumption.
Qed.

Theorem pn_string_context_success hashes st rank memo parent payload p growth totalFuel state offset length values final :
 PNCode p growth -> PNContext hashes st rank memo(heap state) ->
 NLive st parent -> persistent parent=true -> StringQuery(heap state)offset length payload ->
 invoke p(exec p totalFuel)"pi_nstr"[encode parent;offset;length]state=Ok(values,final) ->
 exists result after,PNInternerPost hashes st rank memo(NString parent payload)state values final result after.
Proof.
 intros Code Context ParentLive ParentPersistent Query Run.
 destruct Code as[Outer Arm FindMemo PutMemo Anon Num Str Copy Alloc AnonFind AnonPush AnonIntern
  NumFind NumPush NumIntern Hash Eq Match StrFind StrPush StrIntern NumBases StrBases].
 destruct Context as[WF Fits Strings Stores Slices Pool Physical Sound].
 destruct(pi_nstr_persistent_memo_success hashes st rank memo parent payload p totalFuel state offset length values final
  WF ParentLive ParentPersistent Stores Slices Pool Query Physical Str Copy Alloc StrBases Hash Eq Match StrFind StrPush StrIntern Run)
 as[result[after[fuel[ready[saved[offAfter[interAfter[Post[MemoFrame PhysicalAfter]]]]]]]]].
 pose proof(@persistent_string_values hashes st rank p totalFuel state parent offset length payload
  values final result after fuel ready saved offAfter interAfter Post)as Values.
 pose proof(@persistent_string_locals hashes st rank p totalFuel state parent offset length payload
  values final result after fuel ready saved offAfter interAfter Post)as Locals.
 pose proof(@persistent_string_checked hashes st rank p totalFuel state parent offset length payload
  values final result after fuel ready saved offAfter interAfter Post)as Checked.
 pose proof(@persistent_string_stores hashes st rank p totalFuel state parent offset length payload
  values final result after fuel ready saved offAfter interAfter Post)as StoresAfter.
 pose proof(@persistent_string_slices hashes st rank p totalFuel state parent offset length payload
  values final result after fuel ready saved offAfter interAfter Post)as SlicesAfter.
 pose proof(@persistent_string_pool hashes st rank p totalFuel state parent offset length payload
  values final result after fuel ready saved offAfter interAfter Post)as PoolAfter.
 pose proof(@persistent_string_keep hashes st rank p totalFuel state parent offset length payload
  values final result after fuel ready saved offAfter interAfter Post)as Keep.
 pose proof(@persistent_string_saved_flag hashes st rank p totalFuel state parent offset length payload
  values final result after fuel ready saved offAfter interAfter Post)as SavedFlag.
 destruct(n_promotion_string_view_ok st parent payload ParentLive ParentPersistent)
  as[ViewValid ViewPersistent].
 pose proof(proj1(proj2 Query))as PayloadValid.
 destruct(n_promotion_checked_state hashes st rank (NString parent payload) result after WF Fits Strings
  ViewValid ViewPersistent I PayloadValid Checked)
 as[AfterWF[Extension[AfterFits[AfterStrings[ResultPersistent ResultView]]]]].
 assert(SoundAfter:NamePromotionMemoSound after memo).
 { exact(name_memo_sound_checked hashes st rank (NString parent payload) result after memo
    (n_promotion_rank hashes st rank WF)Sound Checked). }
 assert(ContextAfter:PNContext hashes after(nPersistentInternRank st rank (NString parent payload))memo(heap final)).
 { constructor;assumption. }
 assert(Flag:scratchFlag(heap final)=scratchFlag(heap state)).
 { destruct SavedFlag as[Restored Saved];rewrite Restored;exact Saved. }
 exists result,after;constructor;assumption.
Qed.

End AguaLArenaNamePromotionActualContext.
Print Assumptions AguaLArenaNamePromotionActualContext.pn_anon_context_success.
Print Assumptions AguaLArenaNamePromotionActualContext.pn_number_context_success.
Print Assumptions AguaLArenaNamePromotionActualContext.pn_string_context_success.
