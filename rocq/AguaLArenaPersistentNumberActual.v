(** Source-only F2 numeric bridge. Bounded numeric cons entries come from
    the ORIGINAL eleven-clause invariant and explicit node representability.
    The actual interner runs on the flag-cleared image, with full physical
    NameStores but no typed WF premise for that image. Actual miss output
    derives strict capacity and the exact ordinary checked successor. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaPairFind AguaLArenaNameGraph AguaLArenaNameGraphAppend
 AguaLArenaNameFreshView AguaLArenaNameStores AguaLArenaNumberFreshDenotation
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameRank
 AguaLArenaTypedNameOperations AguaLArenaTypedNameInternTables AguaLArenaTypedNameInternAppend
 AguaLArenaTypedNameIntern AguaLArenaTypedNameNumberKeys AguaLArenaTypedNameNumberProjection
 AguaLArenaTypedNamePromotionWF AguaLArenaNameReflag AguaLArenaWordInternModel
 AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode
 AguaLArenaProtectedObservations AguaLTypedNameNumberInternModel AguaLTypedNameNumberInternExecution.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaPairFind AguaLArenaNameGraph AguaLArenaNameGraphAppend
 AguaLArenaNameFreshView AguaLArenaNameStores AguaLArenaNumberFreshDenotation
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameRank
 AguaLArenaTypedNameOperations AguaLArenaTypedNameInternTables AguaLArenaTypedNameInternAppend
 AguaLArenaTypedNameIntern AguaLArenaTypedNameNumberKeys AguaLArenaTypedNameNumberProjection
 AguaLArenaTypedNamePromotionWF AguaLArenaNameReflag AguaLArenaWordInternModel
 AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode
 AguaLArenaProtectedObservations AguaLTypedNameNumberInternModel AguaLTypedNameNumberInternExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPersistentNumberActual.

Theorem promotion_number_entries_fit_p hashes st rank :
 NPromotionWFAt hashes st rank -> NStoreNumbersFit st ->
 NumberEntriesFit(entries(nNums(nPers st))).
Proof.
 intros WF Fits[parent number]h Member.
 destruct(find_entry_present(handle NameKind*nat)(handle NameKind)nNumberKeyEq(parent,number)h
  (entries(nNums(nPers st)))n_number_key_eq_law Member)as[found Hit].
 change(nTableFind(nPers st)(NNumber parent number)=Some found)in Hit.
 destruct(proj1(n_promotion_cons_p hashes st rank WF(NNumber parent number)found)Hit)as[View Tier].
 exact(n_store_number_fits st found parent number Fits View).
Qed.

Theorem promotion_number_find_off hashes st rank parent num :
 NPromotionWFAt hashes st rank -> NStoreNumbersFit st ->
 find pairEq(numRows(persistentNames(nStoreGraph(nReflag st false))))(encode parent,num)=
 nTableFind(nPers st)(numberQuery parent num).
Proof.
 intros WF Fits;rewrite <-(word_number_encode num)at 1.
 apply number_table_find_projection;[|apply word_number_fits].
 exact(promotion_number_entries_fit_p hashes st rank WF Fits).
Qed.

Lemma promotion_number_off_append_graph hashes st parent num :
 NumberEntriesFit(entries(nNums(nPers st))) ->
 nStoreGraph(nStoreAppend hashes(nReflag st false)(numberQuery parent num))=
 appendNameGraph(nStoreGraph(nReflag st false))false(NodeNum(encode parent)num)
  (nStoreDerOfView hashes(nReflag st false)(numberQuery parent num))
  (nStoreFresh(nReflag st false)(numberQuery parent num)).
Proof.
 intro Entries;unfold nStoreGraph,nStoreAppend,appendNameGraph,numberQuery.
 cbn[nReflag nPers nScr nScratchOn persistentNames scratchNames nameScratchOpen].
 rewrite number_rows_push_projection by(first[exact Entries|apply word_number_fits]).
 rewrite word_number_encode;reflexivity.
Qed.

Theorem promotion_number_after_off_projection hashes st rank m parent num :
 NPromotionWFAt hashes st rank -> NStoreNumbersFit st ->
 NameStores(nStoreGraph(nReflag st false))m ->
 nStoreCapOK(nReflag st false)(numberQuery parent num) ->
 numberAfter(nStoreGraph(nReflag st false))m false(encode parent)num
  (nStoreDerOfView hashes(nReflag st false)(numberQuery parent num))=
 nStoreGraph(nStoreAppend hashes(nReflag st false)(numberQuery parent num)).
Proof.
 intros WF Fits Stores Cap;unfold numberAfter.
pose proof(number_selected_fresh_word(nReflag st false)m parent num Stores Cap)as Fresh.
 cbn[nReflag nScratchOn]in Fresh.
 rewrite Fresh,decode_encode.
 symmetry;apply promotion_number_off_append_graph.
 exact(promotion_number_entries_fit_p hashes st rank WF Fits).
Qed.

Definition PersistentNumberOffPost hashes st parent num value mf : Prop :=
 exists h offAfter,nStoreInternChecked hashes(nReflag st false)(numberQuery parent num)=Some(h,offAfter) /\
 value=encode h /\ NameStores(nStoreGraph offAfter)mf.

Theorem promotion_number_outcome_off hashes st rank parent num value m mf :
 NPromotionWFAt hashes st rank -> NStoreNumbersFit st ->
 NameStores(nStoreGraph(nReflag st false))m ->
 NumberActualOutcome(nStoreGraph(nReflag st false))m(encode parent)num
  (nStoreDerOfView hashes(nReflag st false)(numberQuery parent num))value mf ->
 PersistentNumberOffPost hashes st parent num value mf.
Proof.
 intros WF Fits Stores Outcome;destruct Outcome as[Hit|[Scratch|Push]].
 - destruct Hit as[i[Value[Bound[Hit Memory]]]].
   rewrite(promotion_number_find_off hashes st rank parent num WF Fits)in Hit.
   rewrite <-Value in Hit.
   assert(Encoded:value=encode(@decode NameKind value)).
   { symmetry;apply encode_decode;rewrite Value;apply schema_handle_fit;
     [apply constructor_schema_wf|reflexivity|exact Bound]. }
   exists(@decode NameKind value),(nReflag st false);split.
   + apply n_checked_hit;apply n_store_find_persistent;exact Hit.
   + split;[exact Encoded|rewrite Memory;exact Stores].
 - destruct Scratch as[Miss[On Branch]];discriminate On.
 - destruct Push as[Miss[Off[Value Post]]].
   rewrite(promotion_number_find_off hashes st rank parent num WF Fits)in Miss.
   pose proof(number_after_typed_capacity(nReflag st false)m mf parent num
    (nStoreDerOfView hashes(nReflag st false)(numberQuery parent num))Post)as Cap.
   pose proof(promotion_number_after_off_projection hashes st rank m parent num WF Fits Stores Cap)as Projection.
   exists(nStoreFresh(nReflag st false)(numberQuery parent num)),
    (nStoreAppend hashes(nReflag st false)(numberQuery parent num));split.
   + apply n_checked_miss;[|exact Cap].
     unfold nStoreFind;cbn[nReflag nPers nScratchOn];rewrite Miss;reflexivity.
   + split.
     * rewrite Value;exact(number_selected_fresh_word(nReflag st false)m parent num Stores Cap).
     * rewrite Projection in Post;exact Post.
Qed.

Theorem promotion_number_actual_off hashes st rank parent num p fuel name findName pushName pb sb s values final :
 NPromotionWFAt hashes st rank -> NStoreNumbersFit st ->
 NameStores(nStoreGraph(nReflag st false))(heap s) ->
 WordBases(constructorSchema CNum)pb sb ->
 lookup p findName=Some exactNumberFind -> lookup p pushName=Some completeNumberPush ->
 lookup p name=Some(exactNumberIntern findName pushName pb sb) ->
 invoke p(exec p fuel)name[encode parent;num]s=Ok(values,final) ->
 exists h offAfter,values=[encode h] /\ locals final=locals s /\
 nStoreInternChecked hashes(nReflag st false)(numberQuery parent num)=Some(h,offAfter) /\
 NameStores(nStoreGraph offAfter)(heap final) /\ ConstructorFrame CNum(heap s)(heap final).
Proof.
 intros WF Fits Stores Bases Find Push Lookup Run.
 destruct(number_invoke_actual(nStoreGraph(nReflag st false))p fuel name findName pushName pb sb s
  (encode parent)num values final(nStoreDerOfView hashes(nReflag st false)(numberQuery parent num))
  Stores Bases Find Push Lookup Run)as[Locals[value[Values[Frame Outcome]]]].
 destruct(promotion_number_outcome_off hashes st rank parent num value(heap s)(heap final)
  WF Fits Stores Outcome)as[h[offAfter[Checked[Value Post]]]].
 exists h,offAfter;split;[rewrite <-Value;exact Values|split;[exact Locals|]].
 split;[exact Checked|split;assumption].
Qed.

End AguaLArenaPersistentNumberActual.
Print Assumptions AguaLArenaPersistentNumberActual.promotion_number_entries_fit_p.
Print Assumptions AguaLArenaPersistentNumberActual.promotion_number_find_off.
Print Assumptions AguaLArenaPersistentNumberActual.promotion_number_off_append_graph.
Print Assumptions AguaLArenaPersistentNumberActual.promotion_number_after_off_projection.
Print Assumptions AguaLArenaPersistentNumberActual.promotion_number_outcome_off.
Print Assumptions AguaLArenaPersistentNumberActual.promotion_number_actual_off.
