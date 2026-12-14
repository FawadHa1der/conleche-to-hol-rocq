(** Source-only F3 successful pi_nanon composition. Original eleven-clause
    WF derives the empty persistent anonymous table on a miss. Actual
    WF-free intern_nanon execution supplies the exact physical successor
    and checked typed outcome. The identical arbitrary saved flag word is
    restored. No typed WF is asserted on retained scratch tables while the flag is cleared.
    Recursion, failures, reset and native code are open. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLCoreGrowth AguaLArenaMemory
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots AguaLArenaStoreReflag
 AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaNameStringSlices
 AguaLArenaPool AguaLArenaPoolGrow0 AguaLArenaNameLiveSliceFrame AguaLTypedNameStringQuery
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameRank
 AguaLArenaTypedNameDenotation AguaLArenaTypedNameStringBytes
 AguaLArenaTypedNameOperations AguaLArenaTypedNameInternAppend AguaLArenaTypedNameIntern
 AguaLArenaTypedNamePromotionWF AguaLArenaTypedNamePersistentOps AguaLArenaTypedNamePersistentWF
 AguaLArenaTypedNamePersistentDenotation AguaLArenaTypedNamePersistentOverlays
 AguaLArenaNameReflag AguaLArenaFindCode AguaLArenaNullaryPushCode
 AguaLArenaNullaryInternCode AguaLArenaProtectedObservations AguaLArenaPersistentAnonActual
 AguaLArenaNameAnonPromotionBracket AguaLArenaPersistentAnonPoolFrame AguaCheckerSourcePart040.
Import ListNotations X64Words AguaL AguaLCoreGrowth AguaLArenaMemory
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots AguaLArenaStoreReflag
 AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaNameStringSlices
 AguaLArenaPool AguaLArenaPoolGrow0 AguaLArenaNameLiveSliceFrame AguaLTypedNameStringQuery
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameRank
 AguaLArenaTypedNameDenotation AguaLArenaTypedNameStringBytes
 AguaLArenaTypedNameOperations AguaLArenaTypedNameInternAppend AguaLArenaTypedNameIntern
 AguaLArenaTypedNamePromotionWF AguaLArenaTypedNamePersistentOps AguaLArenaTypedNamePersistentWF
 AguaLArenaTypedNamePersistentDenotation AguaLArenaTypedNamePersistentOverlays
 AguaLArenaNameReflag AguaLArenaFindCode AguaLArenaNullaryPushCode
 AguaLArenaNullaryInternCode AguaLArenaProtectedObservations AguaLArenaPersistentAnonActual
 AguaLArenaNameAnonPromotionBracket AguaLArenaPersistentAnonPoolFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPersistentAnonPromotion.
Local Opaque word byte U W set64.

(** Every field is a derived conclusion, including the nested call and
    frame. Neither this record nor a final-store relation is an input. *)
Record PersistentAnonPromotion hashes st rank p totalFuel state returned final
 h ns fuel saved offAfter interAfter : Prop := {
 persistent_anon_fuel:totalFuel=Datatypes.S fuel;
 persistent_anon_bracket:PiNAnonBracket p(exec p fuel)
  (State(heap state)(localsInit[]))saved[encode h]interAfter;
 persistent_anon_off_checked:nStoreInternChecked hashes(nReflag st false)NAnonymous =Some(h,offAfter);
 persistent_anon_off_frame:ConstructorFrame CAnon(reflagMemory(heap state)(W 0))(heap interAfter);
 persistent_anon_restored_store:ns=nReflag offAfter(nScratchOn st);
 persistent_anon_final_memory:heap final=reflagMemory(heap interAfter)saved;
 persistent_anon_values:returned=[encode h];
 persistent_anon_locals:locals final=locals state;
 persistent_anon_checked:nPersistentInternChecked hashes st NAnonymous =Some(h,ns);
 persistent_anon_typed_result:
  NPromotionWFAt hashes ns(nPersistentInternRank st rank NAnonymous) /\
  persistent h=true /\ nStoreView ns h=Some NAnonymous /\
  nStoreDerived ns h=nStoreDerOfView hashes st NAnonymous /\
  nScr ns=nScr st /\ nScratchOn ns=nScratchOn st /\
  (forall i out,nStoreView st i=Some out -> nStoreView ns i=Some out) /\
  (forall i,NLive st i -> nStoreDerived ns i=nStoreDerived st i);
 persistent_anon_miss: nTableFind(nPers st)NAnonymous=None ->
  ns=nPersistentAppend hashes st NAnonymous /\ h=nPersistentFresh st NAnonymous /\
  index h=0 /\ encode h=W 0 /\ nTableSizeOf(nPers st)NAnonymous=0%nat /\
  nTableSizeOf(nPers ns)NAnonymous=1%nat;
 persistent_anon_numbers_fit:NStoreNumbersFit st -> NStoreNumbersFit ns;
 persistent_anon_strings_valid:NStoreStringsValid st -> NStoreStringsValid ns;
 persistent_anon_old_meanings:forall i,NLive st i ->
  nPersistentInternRank st rank NAnonymous i=rank i /\ nDenote ns i=nDenote st i;
 persistent_anon_stores:NameStores(nStoreGraph ns)(heap final);
 persistent_anon_slices:NameStringSlices(heap final);
 persistent_anon_pool:PoolOK(heap final);
 persistent_anon_keep:PoolSlKeep(heap state)(heap final);
 persistent_anon_queries:forall offset length payload,StringQuery(heap state)offset length payload ->
  StringQuery(heap final)offset length payload;
 persistent_anon_saved_flag:scratchFlag(heap final)=saved /\ saved=scratchFlag(heap state)
}.

Theorem pi_nanon_persistent_success hashes st rank p totalFuel state returned final growth :
 NPromotionWFAt hashes st rank ->
 NameStores(nStoreGraph st)(heap state) -> NameStringSlices(heap state) -> PoolOK(heap state) ->
 lookup p "pi_nanon"=Some AguaCheckerSourceFn1280 ->
 lookup p "nanon_find"=Some(exactNullaryFind 34) ->
 lookup p "nanon_push"=Some(exactNullaryPush 33 34(W 34)growth) ->
 lookup p "intern_nanon"=Some(exactNullaryIntern "nanon_find" "nanon_push") ->
 invoke p(exec p totalFuel)"pi_nanon"[]state=Ok(returned,final) ->
 exists h ns fuel saved offAfter interAfter,
  PersistentAnonPromotion hashes st rank p totalFuel state returned final
   h ns fuel saved offAfter interAfter.
Proof.
 intros WF Stores Slices Pool Lookup Find Push InternLookup Run.
 destruct(pi_nanon_literal_success p totalFuel state returned final Lookup Run)
  as[Locals[fuel[saved[values[interAfter[Fuel[Bracket[Values Memory]]]]]]]].
 pose proof(pi_nanon_bracket_words _ _ _ _ _ _ Bracket)as[Saved[Cleared Restored]].
 change(scratchFlag(heap state)=saved)in Saved.
 pose proof(typed_name_stores_reflag st(heap state)(W 0)Stores)as OffStores.
 rewrite X64Words.eqb_refl in OffStores;cbn[negb]in OffStores.
 pose proof(name_string_slices_reflag(heap state)(W 0)Slices)as OffSlices.
 pose proof(reflag_pool_ok(heap state)(W 0)Pool)as OffPool.
 pose proof(pi_nanon_actual_intern _ _ _ _ _ _ Bracket)as Intern.
 destruct(promotion_anon_actual_off hashes st rank p fuel "intern_nanon" "nanon_find" "nanon_push"
  growth(piNAnonCleared(State(heap state)(localsInit[]))saved)
  values interAfter WF OffStores Find Push InternLookup Intern)
  as[h[offAfter[InternValues[InternLocals[OffChecked[AfterStores Frame]]]]]].
 subst values;cbn[hd]in Values.
 assert(Valid:NViewOK st NAnonymous).
 { intros c Child;inversion Child. }
 assert(Persistent:NViewPersistent NAnonymous).
 { intros c Child;inversion Child. }
 set(ns:=nReflag offAfter(nScratchOn st)).
 assert(Checked:nPersistentInternChecked hashes st NAnonymous =Some(h,ns)).
 { exact(n_persistent_checked_from_off hashes st NAnonymous h offAfter Persistent OffChecked). }
 pose proof(n_persistent_checked_spec hashes st rank NAnonymous h ns WF Valid Persistent Checked)as Typed.
 assert(SavedMode:negb(eqb saved(W 0))=nScratchOn st).
 { rewrite <-Saved;exact(proj1(proj1 Stores)). }
 change(heap final=reflagMemory(heap interAfter)saved)in Memory.
 assert(FinalStores:NameStores(nStoreGraph ns)(heap final)).
 { rewrite Memory;pose proof(typed_name_stores_reflag offAfter(heap interAfter)saved AfterStores)as RestoredStores.
   rewrite SavedMode in RestoredStores;exact RestoredStores. }
 assert(FinalSlices:NameStringSlices(heap final)).
 { rewrite Memory;apply name_string_slices_reflag.
   eapply other_constructor_name_string_slices with(c:=CAnon);[discriminate|exact Frame|exact OffSlices]. }
 assert(AfterPool:PoolOK(heap interAfter)).
 { eapply anon_constructor_pool_ok;[exact Frame|exact OffPool]. }
 assert(FinalPool:PoolOK(heap final)).
 { rewrite Memory;apply reflag_pool_ok;exact AfterPool. }
 assert(Keep:PoolSlKeep(heap state)(heap final)).
 { rewrite Memory;eapply slkeep_trans;[exact(reflag_pool_keep(heap state)(W 0))|].
   eapply slkeep_trans;[apply anon_constructor_pool_keep;exact Frame|apply reflag_pool_keep]. }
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
 - intro Miss.
   destruct(promotion_anon_miss_successor hashes st rank WF Miss)as[MissChecked[Size Count]].
   rewrite Checked in MissChecked.
   assert (Pair : forall (a b : handle NameKind) (x y : NStore),
     Some (a,x) = Some (b,y) -> a = b /\ x = y).
   { intros a b x y Same. injection Same as H K. exact (conj H K). }
   destruct (Pair _ _ _ _ MissChecked) as [Handle Store].
   destruct(promotion_anon_miss_fresh hashes st rank WF Miss)as[Cap[Fresh[Index Encoded]]].
   split;[exact Store|split;[exact Handle|split]].
   + rewrite Handle;exact Index.
   + split;[rewrite Handle;exact Encoded|split].
     * exact(promotion_anon_miss_size hashes st rank WF Miss).
     * rewrite Store;exact Size.
 - intro Fits;apply(n_persistent_checked_numbers_fit hashes st NAnonymous h ns Fits);[|exact Checked].
   intro Miss;exact I.
 - intro Strings;apply(n_persistent_checked_strings_valid hashes st NAnonymous h ns Strings);[|exact Checked].
   intro Miss;exact I.
 - intros i Live;split.
   + exact(n_persistent_checked_rank_old hashes st rank NAnonymous h ns i Checked Live).
   + exact(n_persistent_checked_denote_old hashes st rank NAnonymous h ns
      (n_promotion_rank hashes st rank WF)Checked i Live).
 - exact FinalStores.
 - exact FinalSlices.
 - exact FinalPool.
 - exact Keep.
 - intros offset length payload Query;exact(slkeep_string_query(heap state)(heap final)offset length payload Pool Keep Query).
 - split;[|symmetry;exact Saved].
   rewrite Memory;unfold scratchFlag;apply reflag_flag_read.
   exact(pi_nanon_restore_bound _ _ _ _ _ _ Bracket).
Qed.

End AguaLArenaPersistentAnonPromotion.
Print Assumptions AguaLArenaPersistentAnonPromotion.pi_nanon_persistent_success.
