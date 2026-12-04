(** Source-only successful pi_nstr composition. The exact call yields the
    optional copy, saved-word clear, actual WF-free intern_nstr and exact
    saved-word restoration. Eleven-clause promotion WF is proved only for
    the original and restored typed stores, never for the cleared image.
    An already-live persistent parent and exact code lookups remain explicit.
    Recursive promoteN, abort restoration and physical reset are not proved. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLCoreGrowth AguaLArenaMemory
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots AguaLArenaStoreReflag
 AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores AguaLArenaNameStringSlices
 AguaLArenaPool AguaLArenaPoolGrow0 AguaLArenaNameLiveSliceFrame AguaLTypedNameStringQuery
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameRank
 AguaLArenaTypedNameOperations AguaLArenaTypedNameInternAppend AguaLArenaTypedNameIntern
 AguaLArenaTypedNamePromotionWF AguaLArenaTypedNamePersistentOps AguaLArenaTypedNamePersistentWF
 AguaLArenaNameReflag AguaLArenaPersistentStringPoolFrame
 AguaLArenaWordInternModel AguaLArenaStringReadCode AguaLArenaStringFindCode AguaLArenaStringPushCode AguaLArenaStringInternCode
 AguaLArenaProtectedObservations AguaLTypedNameStringInternActual
 AguaLArenaNameStringPromotionBracket AguaLArenaNameStringPromotionPreparation
 AguaCheckerSourcePart040 AguaCheckerSourcePart041.
Import ListNotations X64Words AguaL AguaLCoreGrowth AguaLArenaMemory
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots AguaLArenaStoreReflag
 AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores AguaLArenaNameStringSlices
 AguaLArenaPool AguaLArenaPoolGrow0 AguaLArenaNameLiveSliceFrame AguaLTypedNameStringQuery
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameRank
 AguaLArenaTypedNameOperations AguaLArenaTypedNameInternAppend AguaLArenaTypedNameIntern
 AguaLArenaTypedNamePromotionWF AguaLArenaTypedNamePersistentOps AguaLArenaTypedNamePersistentWF
 AguaLArenaNameReflag AguaLArenaPersistentStringPoolFrame
 AguaLArenaWordInternModel AguaLArenaStringReadCode AguaLArenaStringFindCode AguaLArenaStringPushCode AguaLArenaStringInternCode
 AguaLArenaProtectedObservations AguaLTypedNameStringInternActual
 AguaLArenaNameStringPromotionBracket AguaLArenaNameStringPromotionPreparation.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPersistentStringPromotion.
Local Opaque word byte U W set64.

(** A transparent result record, never a theorem premise. In particular its
    nested calls, checked result, WF and memory frames are derived below. *)
Record PersistentStringPromotion hashes st rank p totalFuel state parent offset length payload
 returned final h ns fuel ready saved offAfter interAfter:Prop:={
 persistent_string_fuel:totalFuel=Datatypes.S fuel;
 persistent_string_copy:PiNStrCopyReady p(exec p fuel)
  (State(heap state)(localsInit[encode parent;offset;length]))ready;
 persistent_string_preparation:PiNStrPreparation(nStoreGraph st)(heap state)offset length payload ready;
 persistent_string_arguments:locals ready 0=encode parent /\ locals ready 2=length;
 persistent_string_bracket:PiNStrBracket p(exec p fuel)ready saved[encode h]interAfter;
 persistent_string_off_checked:nStoreInternChecked hashes(nReflag st false)(NString parent payload)=Some(h,offAfter);
 persistent_string_restored_store:ns=nReflag offAfter(nScratchOn st);
 persistent_string_final_memory:heap final=reflagMemory(heap interAfter)saved;
 persistent_string_values:returned=[encode h];
 persistent_string_locals:locals final=locals state;
 persistent_string_checked:nPersistentInternChecked hashes st(NString parent payload)=Some(h,ns);
 persistent_string_typed_result:
  NPromotionWFAt hashes ns(nPersistentInternRank st rank(NString parent payload)) /\
  persistent h=true /\ nStoreView ns h=Some(NString parent payload) /\
  nStoreDerived ns h=nStoreDerOfView hashes st(NString parent payload) /\
  nScr ns=nScr st /\ nScratchOn ns=nScratchOn st /\
  (forall i out,nStoreView st i=Some out->nStoreView ns i=Some out) /\
  (forall i,NLive st i->nStoreDerived ns i=nStoreDerived st i);
 persistent_string_stores:NameStores(nStoreGraph ns)(heap final);
 persistent_string_slices:NameStringSlices(heap final);
 persistent_string_pool:PoolOK(heap final);
 persistent_string_keep:PoolSlKeep(heap state)(heap final);
 persistent_string_original_query:StringQuery(heap final)offset length payload;
 persistent_string_low_query:StringQuery(heap final)(locals ready 1)length payload;
 persistent_string_saved_flag:scratchFlag(heap final)=saved /\ saved=scratchFlag(heap state)
}.

Theorem pi_nstr_persistent_success hashes st rank parent payload p totalFuel state offset length returned final:
 NPromotionWFAt hashes st rank->NLive st parent->persistent parent=true->
 NameStores(nStoreGraph st)(heap state)->NameStringSlices(heap state)->
 PoolOK(heap state)->StringQuery(heap state)offset length payload->
 lookup p "pi_nstr"=Some AguaCheckerSourceFn1282->
 lookup p "pool_copy0"=Some AguaCheckerSourceFn1314->
 lookup p "pool_alloc0"=Some AguaCheckerSourceFn1312->
 WordBases(constructorSchema CStr)(W 67108864)(W 2214592512)->
 lookup p "lit_hash"=Some exactLitHash->lookup p "limbs_eq"=Some exactLimbsEq->
 lookup p "nstr_match"=Some(exactNameStringMatch "limbs_eq")->
 lookup p "nstr_find"=Some(exactStringFind "nstr_match")->
 lookup p "nstr_push"=Some completeStringPush->
 lookup p "intern_nstr"=Some(exactStringIntern "lit_hash" "nstr_find" "nstr_push"(W 67108864)(W 2214592512))->
 invoke p(exec p totalFuel)"pi_nstr"[encode parent;offset;length]state=Ok(returned,final)->
 exists h ns fuel ready saved offAfter interAfter,
  PersistentStringPromotion hashes st rank p totalFuel state parent offset length payload
   returned final h ns fuel ready saved offAfter interAfter.
Proof.
 intros WF ParentLive ParentPersistent Stores Slices Pool Query Lookup Copy Alloc Bases Hash Eq Match Find Push InternLookup Run.
 destruct(pi_nstr_literal_prepared(nStoreGraph st)p totalFuel state(encode parent)offset length payload returned final
  Lookup Copy Alloc Pool Query Slices Stores Run)
 as[Locals[fuel[ready[saved[values[interAfter[Fuel[Path[Bracket[Prepared[Parent[Length[Values[Memory[Saved FinalFlag]]]]]]]]]]]]]]].
 pose proof(pi_prepared_stores _ _ _ _ _ _ Prepared)as ReadyStores.
 pose proof(pi_prepared_slices _ _ _ _ _ _ Prepared)as ReadySlices.
 pose proof(pi_prepared_query _ _ _ _ _ _ Prepared)as ReadyQuery.
 pose proof(pi_prepared_pool _ _ _ _ _ _ Prepared)as ReadyPool.
 pose proof(pi_prepared_low _ _ _ _ _ _ Prepared)as Low.
 pose proof(typed_name_stores_reflag st(heap ready)(W 0)ReadyStores)as OffStores.
 rewrite X64Words.eqb_refl in OffStores;cbn[negb]in OffStores.
 pose proof(name_string_slices_reflag(heap ready)(W 0)ReadySlices)as OffSlices.
 pose proof(string_query_reflag(heap ready)(W 0)(locals ready 1)length payload ReadyQuery)as OffQuery.
 pose proof(reflag_pool_ok(heap ready)(W 0)ReadyPool)as OffPool.
 pose proof(pi_nstr_actual_intern _ _ _ _ _ _ Bracket)as Intern.
 rewrite Parent,Length in Intern.
 destruct(string_actual_typed hashes(nReflag st false)parent payload p fuel
  "intern_nstr" "lit_hash" "nstr_find" "nstr_match" "limbs_eq" "nstr_push"
  (W 67108864)(W 2214592512)(piNStrCleared ready saved)(locals ready 1)length values interAfter
  OffStores OffSlices OffQuery ltac:(intro Flag;exact Low)Bases Hash Eq Match Find Push InternLookup Intern)
 as[h[offAfter[InternValues[InternLocals[Pure[OffChecked[AfterStores[AfterSlices Frame]]]]]]]].
 subst values;cbn[hd]in Values.
 assert(Valid:NViewOK st(NString parent payload)).
 { intros c Child;cbn[nChildren]in Child;destruct Child as[Same|Empty];[subst c;exact ParentLive|contradiction]. }
 assert(Persistent:NViewPersistent(NString parent payload)).
 { intros c Child;cbn[nChildren]in Child;destruct Child as[Same|Empty];[subst c;exact ParentPersistent|contradiction]. }
 set(ns:=nReflag offAfter(nScratchOn st)).
 assert(Checked:nPersistentInternChecked hashes st(NString parent payload)=Some(h,ns)).
 { exact(n_persistent_checked_from_off hashes st(NString parent payload)h offAfter Persistent OffChecked). }
 pose proof(n_persistent_checked_spec hashes st rank(NString parent payload)h ns WF Valid Persistent Checked)as Typed.
 assert(SavedMode:negb(eqb saved(W 0))=nScratchOn st).
 { rewrite Saved;exact(proj1(proj1 Stores)). }
 change(heap final=reflagMemory(heap interAfter)saved)in Memory.
 assert(FinalStores:NameStores(nStoreGraph ns)(heap final)).
 { rewrite Memory;pose proof(typed_name_stores_reflag offAfter(heap interAfter)saved AfterStores)as Restored.
   rewrite SavedMode in Restored;exact Restored. }
 assert(FinalSlices:NameStringSlices(heap final)).
 { rewrite Memory;apply name_string_slices_reflag;exact AfterSlices. }
 assert(AfterPool:PoolOK(heap interAfter)).
 { eapply string_constructor_pool_ok;[exact Frame|exact OffPool]. }
 assert(FinalPool:PoolOK(heap final)).
 { rewrite Memory;apply reflag_pool_ok;exact AfterPool. }
 assert(ReadyKeep:PoolSlKeep(heap ready)(heap final)).
 { rewrite Memory;eapply slkeep_trans;[exact(reflag_pool_keep(heap ready)(W 0))|].
   eapply slkeep_trans;[apply string_constructor_pool_keep;exact Frame|apply reflag_pool_keep]. }
 assert(Keep:PoolSlKeep(heap state)(heap final)).
 { eapply slkeep_trans;[exact(pi_prepared_keep _ _ _ _ _ _ Prepared)|exact ReadyKeep]. }
 exists h,ns,fuel,ready,saved,offAfter,interAfter;constructor.
 - exact Fuel.
 - exact Path.
 - exact Prepared.
 - split;assumption.
 - exact Bracket.
 - exact OffChecked.
 - reflexivity.
 - exact Memory.
 - exact Values.
 - exact Locals.
 - exact Checked.
 - exact Typed.
 - exact FinalStores.
 - exact FinalSlices.
 - exact FinalPool.
 - exact Keep.
 - exact(slkeep_string_query(heap state)(heap final)offset length payload Pool Keep Query).
 - exact(slkeep_string_query(heap ready)(heap final)(locals ready 1)length payload ReadyPool ReadyKeep ReadyQuery).
 - split;[rewrite FinalFlag,<-Saved;reflexivity|exact Saved].
Qed.

End AguaLArenaPersistentStringPromotion.
Print Assumptions AguaLArenaPersistentStringPromotion.pi_nstr_persistent_success.
