(** F8-B1 source candidate: actual persistent interner calls preserve memo146.
    Every intermediate state/frame is derived from successful execution and
    the existing exact physical success theorem. Original result records stay
    unchanged. In the string case the omitted constructor frame is rederived
    from the retained actual cleared call, never supplied as a public premise.
    This is not recursive promote_n correctness or a kernel acceptance claim. *)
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
 AguaCheckerSourcePart040 AguaCheckerSourcePart041.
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
 AguaLArenaNamePromotionMemoCodec AguaLArenaNamePromotionMemoPhysical AguaLArenaNamePromotionMemoFrames.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNamePromotionInternerMemo.
Local Opaque word byte U W set64.

Theorem pi_nanon_persistent_memo_success hashes st rank memo p totalFuel state returned final growth :
 NPromotionWFAt hashes st rank ->
 NameStores(nStoreGraph st)(heap state) -> NameStringSlices(heap state) -> PoolOK(heap state) ->
 NamePromotionMemoPhysical(heap state)memo ->
 lookup p "pi_nanon"=Some AguaCheckerSourceFn1280 ->
 lookup p "nanon_find"=Some(exactNullaryFind 34) ->
 lookup p "nanon_push"=Some(exactNullaryPush 33 34(W 34)growth) ->
 lookup p "intern_nanon"=Some(exactNullaryIntern "nanon_find" "nanon_push") ->
 invoke p(exec p totalFuel)"pi_nanon"[]state=Ok(returned,final) ->
 exists h ns fuel saved offAfter interAfter,
 PersistentAnonPromotion hashes st rank p totalFuel state returned final
  h ns fuel saved offAfter interAfter /\
 MemoFrame namePromotionMemoSchema(heap state)(heap final) /\
 NamePromotionMemoPhysical(heap final)memo.
Proof.
 intros WF Stores Slices Pool Physical Lookup Find Push Intern Run.
 destruct(pi_nanon_persistent_success hashes st rank p totalFuel state returned final growth
  WF Stores Slices Pool Lookup Find Push Intern Run)
 as[h[ns[fuel[saved[offAfter[interAfter Post]]]]]].
 pose proof(@persistent_anon_off_frame hashes st rank p totalFuel state returned final
  h ns fuel saved offAfter interAfter Post)as OffFrame.
 pose proof(@persistent_anon_final_memory hashes st rank p totalFuel state returned final
  h ns fuel saved offAfter interAfter Post)as Memory.
 assert(Frame:MemoFrame namePromotionMemoSchema(heap state)(heap final)).
 { rewrite Memory.
   eapply name_memo_frame_trans.
   - exact(name_memo_reflag_frame(heap state)(W 0)).
   - eapply name_memo_frame_trans.
     + exact(name_memo_constructor_frame CAnon(reflagMemory(heap state)(W 0))
        (heap interAfter)OffFrame).
     + exact(name_memo_reflag_frame(heap interAfter)saved). }
 exists h,ns,fuel,saved,offAfter,interAfter;split;[exact Post|split;[exact Frame|]].
 exact(name_memo_physical_frame(heap state)(heap final)memo Frame Physical).
Qed.

Theorem pi_nnum_persistent_memo_success hashes st rank memo parent num p totalFuel state returned final :
 NPromotionWFAt hashes st rank -> NStoreNumbersFit st ->
 NLive st parent -> persistent parent=true ->
 NameStores(nStoreGraph st)(heap state) -> NameStringSlices(heap state) -> PoolOK(heap state) ->
 NamePromotionMemoPhysical(heap state)memo ->
 lookup p "pi_nnum"=Some AguaCheckerSourceFn1281 ->
 WordBases(constructorSchema CNum)(W 134217728)(W 2281701376) ->
 lookup p "nnum_find"=Some exactNumberFind -> lookup p "nnum_push"=Some completeNumberPush ->
 lookup p "intern_nnum"=Some(exactNumberIntern "nnum_find" "nnum_push"(W 134217728)(W 2281701376)) ->
 invoke p(exec p totalFuel)"pi_nnum"[encode parent;num]state=Ok(returned,final) ->
 exists h ns fuel saved offAfter interAfter,
 PersistentNumberPromotion hashes st rank p totalFuel state parent num returned final
  h ns fuel saved offAfter interAfter /\
 MemoFrame namePromotionMemoSchema(heap state)(heap final) /\
 NamePromotionMemoPhysical(heap final)memo.
Proof.
 intros WF Fits ParentLive ParentPersistent Stores Slices Pool Physical Lookup Bases Find Push Intern Run.
 destruct(pi_nnum_persistent_success hashes st rank parent num p totalFuel state returned final
  WF Fits ParentLive ParentPersistent Stores Slices Pool Lookup Bases Find Push Intern Run)
 as[h[ns[fuel[saved[offAfter[interAfter Post]]]]]].
 pose proof(@persistent_number_off_frame hashes st rank p totalFuel state parent num returned final
  h ns fuel saved offAfter interAfter Post)as OffFrame.
 pose proof(@persistent_number_final_memory hashes st rank p totalFuel state parent num returned final
  h ns fuel saved offAfter interAfter Post)as Memory.
 assert(Frame:MemoFrame namePromotionMemoSchema(heap state)(heap final)).
 { rewrite Memory.
   eapply name_memo_frame_trans.
   - exact(name_memo_reflag_frame(heap state)(W 0)).
   - eapply name_memo_frame_trans.
     + exact(name_memo_constructor_frame CNum(reflagMemory(heap state)(W 0))
        (heap interAfter)OffFrame).
     + exact(name_memo_reflag_frame(heap interAfter)saved). }
 exists h,ns,fuel,saved,offAfter,interAfter;split;[exact Post|split;[exact Frame|]].
 exact(name_memo_physical_frame(heap state)(heap final)memo Frame Physical).
Qed.

Theorem pi_nstr_persistent_memo_success hashes st rank memo parent payload p totalFuel state offset length returned final :
 NPromotionWFAt hashes st rank -> NLive st parent -> persistent parent=true ->
 NameStores(nStoreGraph st)(heap state) -> NameStringSlices(heap state) ->
 PoolOK(heap state) -> StringQuery(heap state)offset length payload ->
 NamePromotionMemoPhysical(heap state)memo ->
 lookup p "pi_nstr"=Some AguaCheckerSourceFn1282 ->
 lookup p "pool_copy0"=Some AguaCheckerSourceFn1314 ->
 lookup p "pool_alloc0"=Some AguaCheckerSourceFn1312 ->
 WordBases(constructorSchema CStr)(W 67108864)(W 2214592512) ->
 lookup p "lit_hash"=Some exactLitHash -> lookup p "limbs_eq"=Some exactLimbsEq ->
 lookup p "nstr_match"=Some(exactNameStringMatch "limbs_eq") ->
 lookup p "nstr_find"=Some(exactStringFind "nstr_match") ->
 lookup p "nstr_push"=Some completeStringPush ->
 lookup p "intern_nstr"=Some(exactStringIntern "lit_hash" "nstr_find" "nstr_push"(W 67108864)(W 2214592512)) ->
 invoke p(exec p totalFuel)"pi_nstr"[encode parent;offset;length]state=Ok(returned,final) ->
 exists h ns fuel ready saved offAfter interAfter,
 PersistentStringPromotion hashes st rank p totalFuel state parent offset length payload
  returned final h ns fuel ready saved offAfter interAfter /\
 MemoFrame namePromotionMemoSchema(heap state)(heap final) /\
 NamePromotionMemoPhysical(heap final)memo.
Proof.
 intros WF ParentLive ParentPersistent Stores Slices Pool Query Physical
  Lookup Copy Alloc Bases Hash Eq Match Find Push InternLookup Run.
 destruct(pi_nstr_persistent_success hashes st rank parent payload p totalFuel state offset length returned final
  WF ParentLive ParentPersistent Stores Slices Pool Query Lookup Copy Alloc Bases Hash Eq Match Find Push InternLookup Run)
 as[h[ns[fuel[ready[saved[offAfter[interAfter Post]]]]]]].
 pose proof(@persistent_string_preparation hashes st rank p totalFuel state parent offset length payload
  returned final h ns fuel ready saved offAfter interAfter Post)as Prepared.
 pose proof(@persistent_string_bracket hashes st rank p totalFuel state parent offset length payload
  returned final h ns fuel ready saved offAfter interAfter Post)as Bracket.
 pose proof(@persistent_string_arguments hashes st rank p totalFuel state parent offset length payload
  returned final h ns fuel ready saved offAfter interAfter Post)as[Parent Length].
 pose proof(@persistent_string_final_memory hashes st rank p totalFuel state parent offset length payload
  returned final h ns fuel ready saved offAfter interAfter Post)as Memory.
 pose proof(pi_prepared_stores _ _ _ _ _ _ Prepared)as ReadyStores.
 pose proof(pi_prepared_slices _ _ _ _ _ _ Prepared)as ReadySlices.
 pose proof(pi_prepared_query _ _ _ _ _ _ Prepared)as ReadyQuery.
 pose proof(pi_prepared_low _ _ _ _ _ _ Prepared)as Low.
 pose proof(typed_name_stores_reflag st(heap ready)(W 0)ReadyStores)as OffStores.
 rewrite X64Words.eqb_refl in OffStores;cbn[negb]in OffStores.
 pose proof(name_string_slices_reflag(heap ready)(W 0)ReadySlices)as OffSlices.
 pose proof(string_query_reflag(heap ready)(W 0)(locals ready 1)length payload ReadyQuery)as OffQuery.
 pose proof(pi_nstr_actual_intern p(exec p fuel)ready saved[encode h]interAfter Bracket)as Intern.
 rewrite Parent,Length in Intern.
 (** Re-observe the same successful cleared invocation. Its constructor frame
     was not exported by the old PersistentStringPromotion record. *)
 destruct(string_actual_typed hashes(nReflag st false)parent payload p fuel
  "intern_nstr" "lit_hash" "nstr_find" "nstr_match" "limbs_eq" "nstr_push"
  (W 67108864)(W 2214592512)(piNStrCleared ready saved)(locals ready 1)length[encode h]interAfter
  OffStores OffSlices OffQuery ltac:(intro Flag;exact Low)Bases Hash Eq Match Find Push InternLookup Intern)
 as[observed[observedStore[ObservedValues[ObservedLocals[ObservedPure[ObservedChecked
  [ObservedStores[ObservedSlices OffFrame]]]]]]]].
 change(ConstructorFrame CStr(reflagMemory(heap ready)(W 0))(heap interAfter))in OffFrame.
 assert(Frame:MemoFrame namePromotionMemoSchema(heap state)(heap final)).
 { rewrite Memory.
   eapply name_memo_frame_trans.
   - exact(name_memo_copy_frame(heap state)(heap ready)(pi_prepared_frame _ _ _ _ _ _ Prepared)).
   - eapply name_memo_frame_trans.
     + exact(name_memo_reflag_frame(heap ready)(W 0)).
     + eapply name_memo_frame_trans.
       * exact(name_memo_constructor_frame CStr(reflagMemory(heap ready)(W 0))
          (heap interAfter)OffFrame).
       * exact(name_memo_reflag_frame(heap interAfter)saved). }
 exists h,ns,fuel,ready,saved,offAfter,interAfter;split;[exact Post|split;[exact Frame|]].
 exact(name_memo_physical_frame(heap state)(heap final)memo Frame Physical).
Qed.

End AguaLArenaNamePromotionInternerMemo.
Print Assumptions AguaLArenaNamePromotionInternerMemo.pi_nanon_persistent_memo_success.
Print Assumptions AguaLArenaNamePromotionInternerMemo.pi_nnum_persistent_memo_success.
Print Assumptions AguaLArenaNamePromotionInternerMemo.pi_nstr_persistent_memo_success.
