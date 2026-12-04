(** Source-only F2 successful pi_nnum composition. Original eleven-clause
    WF and explicit numeric representability justify the typed projection;
    actual WF-free intern_nnum execution supplies the off-image checked
    outcome. The identical arbitrary saved flag word is restored. No typed
    WF is asserted on retained scratch tables while the flag is cleared.
    Recursive parent construction, failures, reset and native code are open. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLCoreGrowth AguaLArenaMemory
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots AguaLArenaStoreReflag
 AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaNameStringSlices
 AguaLArenaPool AguaLArenaPoolGrow0 AguaLArenaNameLiveSliceFrame AguaLTypedNameStringQuery
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameRank
 AguaLArenaTypedNameDenotation AguaLArenaTypedNameStringBytes AguaLArenaTypedNameNumberKeys
 AguaLArenaTypedNameOperations AguaLArenaTypedNameInternAppend AguaLArenaTypedNameIntern
 AguaLArenaTypedNamePromotionWF AguaLArenaTypedNamePersistentOps AguaLArenaTypedNamePersistentWF
 AguaLArenaTypedNamePersistentDenotation AguaLArenaTypedNamePersistentOverlays
 AguaLArenaNameReflag AguaLArenaWordInternModel AguaLArenaNumberFindCode
 AguaLArenaNumberPushCode AguaLArenaNumberInternCode AguaLArenaProtectedObservations
 AguaLTypedNameNumberInternModel AguaLArenaPersistentNumberActual
 AguaLArenaNameNumberPromotionBracket AguaLArenaPersistentNumberPoolFrame AguaCheckerSourcePart040.
Import ListNotations X64Words AguaL AguaLCoreGrowth AguaLArenaMemory
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots AguaLArenaStoreReflag
 AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaNameStringSlices
 AguaLArenaPool AguaLArenaPoolGrow0 AguaLArenaNameLiveSliceFrame AguaLTypedNameStringQuery
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameRank
 AguaLArenaTypedNameDenotation AguaLArenaTypedNameStringBytes AguaLArenaTypedNameNumberKeys
 AguaLArenaTypedNameOperations AguaLArenaTypedNameInternAppend AguaLArenaTypedNameIntern
 AguaLArenaTypedNamePromotionWF AguaLArenaTypedNamePersistentOps AguaLArenaTypedNamePersistentWF
 AguaLArenaTypedNamePersistentDenotation AguaLArenaTypedNamePersistentOverlays
 AguaLArenaNameReflag AguaLArenaWordInternModel AguaLArenaNumberFindCode
 AguaLArenaNumberPushCode AguaLArenaNumberInternCode AguaLArenaProtectedObservations
 AguaLTypedNameNumberInternModel AguaLArenaPersistentNumberActual
 AguaLArenaNameNumberPromotionBracket AguaLArenaPersistentNumberPoolFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPersistentNumberPromotion.
Local Opaque word byte U W set64.

(** Every field is a derived conclusion, including the nested call and
    frame. Neither this record nor a final-store relation is an input. *)
Record PersistentNumberPromotion hashes st rank p totalFuel state parent num returned final
 h ns fuel saved offAfter interAfter : Prop := {
 persistent_number_fuel:totalFuel=Datatypes.S fuel;
 persistent_number_bracket:PiNNumBracket p(exec p fuel)
  (State(heap state)(localsInit[encode parent;num]))saved[encode h]interAfter;
 persistent_number_off_checked:nStoreInternChecked hashes(nReflag st false)(numberQuery parent num)=Some(h,offAfter);
 persistent_number_off_frame:ConstructorFrame CNum(reflagMemory(heap state)(W 0))(heap interAfter);
 persistent_number_restored_store:ns=nReflag offAfter(nScratchOn st);
 persistent_number_final_memory:heap final=reflagMemory(heap interAfter)saved;
 persistent_number_values:returned=[encode h];
 persistent_number_locals:locals final=locals state;
 persistent_number_checked:nPersistentInternChecked hashes st(numberQuery parent num)=Some(h,ns);
 persistent_number_typed_result:
  NPromotionWFAt hashes ns(nPersistentInternRank st rank(numberQuery parent num)) /\
  persistent h=true /\ nStoreView ns h=Some(numberQuery parent num) /\
  nStoreDerived ns h=nStoreDerOfView hashes st(numberQuery parent num) /\
  nScr ns=nScr st /\ nScratchOn ns=nScratchOn st /\
  (forall i out,nStoreView st i=Some out -> nStoreView ns i=Some out) /\
  (forall i,NLive st i -> nStoreDerived ns i=nStoreDerived st i);
 persistent_number_numbers_fit:NStoreNumbersFit ns;
 persistent_number_strings_valid:NStoreStringsValid st -> NStoreStringsValid ns;
 persistent_number_old_meanings:forall i,NLive st i ->
  nPersistentInternRank st rank(numberQuery parent num)i=rank i /\ nDenote ns i=nDenote st i;
 persistent_number_stores:NameStores(nStoreGraph ns)(heap final);
 persistent_number_slices:NameStringSlices(heap final);
 persistent_number_pool:PoolOK(heap final);
 persistent_number_keep:PoolSlKeep(heap state)(heap final);
 persistent_number_queries:forall offset length payload,StringQuery(heap state)offset length payload ->
  StringQuery(heap final)offset length payload;
 persistent_number_saved_flag:scratchFlag(heap final)=saved /\ saved=scratchFlag(heap state)
}.

Theorem pi_nnum_persistent_success hashes st rank parent num p totalFuel state returned final :
 NPromotionWFAt hashes st rank -> NStoreNumbersFit st ->
 NLive st parent -> persistent parent=true ->
 NameStores(nStoreGraph st)(heap state) -> NameStringSlices(heap state) -> PoolOK(heap state) ->
 lookup p "pi_nnum"=Some AguaCheckerSourceFn1281 ->
 WordBases(constructorSchema CNum)(W 134217728)(W 2281701376) ->
 lookup p "nnum_find"=Some exactNumberFind -> lookup p "nnum_push"=Some completeNumberPush ->
 lookup p "intern_nnum"=Some(exactNumberIntern "nnum_find" "nnum_push"(W 134217728)(W 2281701376)) ->
 invoke p(exec p totalFuel)"pi_nnum"[encode parent;num]state=Ok(returned,final) ->
 exists h ns fuel saved offAfter interAfter,
  PersistentNumberPromotion hashes st rank p totalFuel state parent num returned final
   h ns fuel saved offAfter interAfter.
Proof.
 intros WF Fits ParentLive ParentPersistent Stores Slices Pool Lookup Bases Find Push InternLookup Run.
 destruct(pi_nnum_literal_success p totalFuel state(encode parent)num returned final Lookup Run)
  as[Locals[fuel[saved[values[interAfter[Fuel[Bracket[Values Memory]]]]]]]].
 pose proof(pi_nnum_bracket_words _ _ _ _ _ _ Bracket)as[Saved[Cleared Restored]].
 change(scratchFlag(heap state)=saved)in Saved.
 pose proof(typed_name_stores_reflag st(heap state)(W 0)Stores)as OffStores.
 rewrite X64Words.eqb_refl in OffStores;cbn[negb]in OffStores.
 pose proof(name_string_slices_reflag(heap state)(W 0)Slices)as OffSlices.
 pose proof(reflag_pool_ok(heap state)(W 0)Pool)as OffPool.
 pose proof(pi_nnum_actual_intern _ _ _ _ _ _ Bracket)as Intern.
 cbn[locals localsInit nth]in Intern.
 destruct(promotion_number_actual_off hashes st rank parent num p fuel "intern_nnum" "nnum_find" "nnum_push"
  (W 134217728)(W 2281701376)(piNNumCleared(State(heap state)(localsInit[encode parent;num]))saved)
  values interAfter WF Fits OffStores Bases Find Push InternLookup Intern)
  as[h[offAfter[InternValues[InternLocals[OffChecked[AfterStores Frame]]]]]].
 subst values;cbn[hd]in Values.
 assert(Valid:NViewOK st(numberQuery parent num)).
 { intros c Child;cbn[numberQuery nChildren]in Child;destruct Child as[Same|Empty];
   [subst c;exact ParentLive|contradiction]. }
 assert(Persistent:NViewPersistent(numberQuery parent num)).
 { intros c Child;cbn[numberQuery nChildren]in Child;destruct Child as[Same|Empty];
   [subst c;exact ParentPersistent|contradiction]. }
 set(ns:=nReflag offAfter(nScratchOn st)).
 assert(Checked:nPersistentInternChecked hashes st(numberQuery parent num)=Some(h,ns)).
 { exact(n_persistent_checked_from_off hashes st(numberQuery parent num)h offAfter Persistent OffChecked). }
 pose proof(n_persistent_checked_spec hashes st rank(numberQuery parent num)h ns WF Valid Persistent Checked)as Typed.
 assert(SavedMode:negb(eqb saved(W 0))=nScratchOn st).
 { rewrite <-Saved;exact(proj1(proj1 Stores)). }
 change(heap final=reflagMemory(heap interAfter)saved)in Memory.
 assert(FinalStores:NameStores(nStoreGraph ns)(heap final)).
 { rewrite Memory;pose proof(typed_name_stores_reflag offAfter(heap interAfter)saved AfterStores)as RestoredStores.
   rewrite SavedMode in RestoredStores;exact RestoredStores. }
 assert(FinalSlices:NameStringSlices(heap final)).
 { rewrite Memory;apply name_string_slices_reflag.
   eapply other_constructor_name_string_slices with(c:=CNum);[discriminate|exact Frame|exact OffSlices]. }
 assert(AfterPool:PoolOK(heap interAfter)).
 { eapply number_constructor_pool_ok;[exact Frame|exact OffPool]. }
 assert(FinalPool:PoolOK(heap final)).
 { rewrite Memory;apply reflag_pool_ok;exact AfterPool. }
 assert(Keep:PoolSlKeep(heap state)(heap final)).
 { rewrite Memory;eapply slkeep_trans;[exact(reflag_pool_keep(heap state)(W 0))|].
   eapply slkeep_trans;[apply number_constructor_pool_keep;exact Frame|apply reflag_pool_keep]. }
 exists h,ns,fuel,saved,offAfter,interAfter;constructor.
 - exact Fuel.
 - exact Bracket.
 - exact OffChecked.
 - exact Frame.
 - reflexivity.
 - exact Memory.
 - exact Values.
 - exact Locals.
 - exact Checked.
 - exact Typed.
 - apply(n_persistent_checked_numbers_fit hashes st(numberQuery parent num)h ns Fits);[|exact Checked].
   intro Miss;apply word_number_fits.
 - intro Strings;apply(n_persistent_checked_strings_valid hashes st(numberQuery parent num)h ns Strings);[|exact Checked].
   intro Miss;exact I.
 - intros i Live;split.
   + exact(n_persistent_checked_rank_old hashes st rank(numberQuery parent num)h ns i Checked Live).
   + exact(n_persistent_checked_denote_old hashes st rank(numberQuery parent num)h ns
      (n_promotion_rank hashes st rank WF)Checked i Live).
 - exact FinalStores.
 - exact FinalSlices.
 - exact FinalPool.
 - exact Keep.
 - intros offset length payload Query;exact(slkeep_string_query(heap state)(heap final)offset length payload Pool Keep Query).
 - split;[|symmetry;exact Saved].
   rewrite Memory;unfold scratchFlag;apply reflag_flag_read.
   exact(pi_nnum_restore_bound _ _ _ _ _ _ Bracket).
Qed.

End AguaLArenaPersistentNumberPromotion.
Print Assumptions AguaLArenaPersistentNumberPromotion.pi_nnum_persistent_success.
