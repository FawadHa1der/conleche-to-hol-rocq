(** Frontend ID writes preserve concrete name representation and complete
    string lifetimes. Parent liveness is recovered from actual finite heap
    readback; it is not a caller-supplied interning conclusion. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax Frontend X64Words AguaL AguaLArenaMemory
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLCoreGrowth
 AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaNameStores
 AguaLArenaNameMemorySyntax AguaLArenaNameStringSlices AguaLArenaStoreReadFrame
 AguaLArenaReadFrameStores AguaLArenaProtectedObservations
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation
 AguaLArenaTypedNameRank AguaLArenaTypedNameWF AguaLFrontIdFrame
 AguaLFrontNameMeaning AguaLFrontNameTable AguaLFrontDecodedCalls AguaLFrontNatIds
 AguaLArenaMemoLayout AguaCheckerSourceProgram AguaCheckerFrontIdEffects
 AguaCheckerFrontIdDecoding AguaCheckerFrontSparseRead AguaCheckerFrontUpdate AguaCheckerFrontGrow.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLCoreGrowth
 AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaNameStores
 AguaLArenaNameMemorySyntax AguaLArenaNameStringSlices AguaLArenaStoreReadFrame
 AguaLArenaReadFrameStores AguaLArenaProtectedObservations
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation
 AguaLArenaTypedNameRank AguaLArenaTypedNameWF AguaLFrontIdFrame
 AguaLFrontNameMeaning AguaLFrontNameTable AguaLFrontDecodedCalls AguaLFrontNatIds AguaLArenaMemoLayout.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontTypedNameFrame.
Local Opaque word byte U W AguaCheckerSourceProgram.

Theorem typed_id_name_stores graph m final :
 FrontIdFrame m final -> NameStores graph m -> NameStores graph final.
Proof.
 intros Frame Stores;apply(name_stores_read_frame graph m final).
 - exact(front_id_store_frame CAnon m final Frame).
 - exact(front_id_store_frame CStr m final Frame).
 - exact(front_id_store_frame CNum m final Frame).
 - apply(front_id_arrays m final Frame);[unfold FrontIdArray;cbn[arr];simpl;intuition discriminate|discriminate].
 - apply(front_id_arrays m final Frame);[unfold FrontIdArray;cbn[arr];simpl;intuition discriminate|discriminate].
 - exact Stores.
Qed.

Theorem typed_id_pool_fields m final : FrontIdFrame m final ->
 poolTop final=poolTop m /\ poolSavedTop final=poolSavedTop m /\ scratchFlag final=scratchFlag m.
Proof.
 intro Frame;split.
 - unfold poolTop;apply(front_id_control m final Frame);unfold FrontIdCounter;simpl;intuition discriminate.
 - split.
   + unfold poolSavedTop,readWord;rewrite(front_id_arrays m final Frame);
     [reflexivity|unfold FrontIdArray;simpl;intuition discriminate|discriminate].
   + unfold scratchFlag;apply(front_id_control m final Frame);unfold FrontIdCounter;simpl;intuition discriminate.
Qed.

Theorem typed_id_name_slices m final :
 FrontIdFrame m final -> NameStringSlices m -> NameStringSlices final.
Proof.
 intros Frame Slices t i Tier Inside.
 pose proof(front_id_store_frame CStr m final Frame)as Records.
 destruct(typed_id_pool_fields m final Frame)as[Top[Saved Flag]].
 rewrite(read_frame_count _ _ _ Records t Tier)in Inside.
 rewrite !(read_framed_field _ _ _ t i _ Records).
 apply(proj2(record_slice_congr m final t _ _ Top Saved));apply Slices;assumption.
Qed.

Theorem typed_id_mode m final : FrontIdFrame m final -> CoreModeOK m -> CoreModeOK final.
Proof.
 intros Frame Mode;destruct(typed_id_pool_fields m final Frame)as[Top[Saved Flag]].
 unfold CoreModeOK;rewrite Top,Flag;exact Mode.
Qed.

Theorem typed_constructor_mode c m final :
 ConstructorFrame c m final -> CoreModeOK m -> CoreModeOK final.
Proof.
 intros Frame Mode;unfold CoreModeOK,scratchFlag,poolTop in *.
 rewrite(protected_open c m final Frame),(protected_pool_top c m final Frame);exact Mode.
Qed.

Theorem typed_id_name_meaning graph m final h value :
 FrontIdFrame m final -> NameStores graph m ->
 FrontNameMeaning m h value -> FrontNameMeaning final h value.
Proof.
 intros Frame Stores[fuel Read];exists fuel.
 rewrite(name_memory_syntax_readback graph final fuel h(typed_id_name_stores graph m final Frame Stores)).
 rewrite(name_memory_syntax_readback graph m fuel h Stores)in Read;exact Read.
Qed.

Theorem typed_name_views_extend st ns :
 (forall h v,nStoreView st h=Some v -> nStoreView ns h=Some v) ->
 NameViewsExtend(nStoreGraph st)(nStoreGraph ns).
Proof.
 intros Extend w node View.
 destruct(Z_lt_ge_dec(U w)hmodulus)as[Fit|Wide].
 - rewrite(n_store_view_projection st w Fit)in View.
   rewrite(n_store_view_projection ns w Fit).
   destruct(nStoreView st(@decode NameKind w))as[v|]eqn:At;[|discriminate].
   rewrite(Extend _ _ At);exact View.
 - unfold nameView in View;rewrite(proj2(Z.ltb_ge _ _)(Z.ge_le _ _ Wide))in View;discriminate.
Qed.

Theorem typed_parent_from_heap hashes st rank m q parent :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NameStores(nStoreGraph st)m ->
 U q<hmodulus -> FrontNameMeaning m q parent ->
 nDenote st(@decode NameKind q)=Some parent /\ NLive st(@decode NameKind q).
Proof.
 intros WF Fits Stores Bound[fuel Read].
 rewrite <-(encode_decode NameKind q Bound)in Read.
 pose proof(n_denote_memory_success_canonical st rank m fuel(@decode NameKind q)parent
  (n_wf_rank hashes st rank WF)Fits Stores Read)as Canonical.
 split;[exact Canonical|].
 apply(proj1(n_denote_live_iff st rank(@decode NameKind q)(n_wf_rank hashes st rank WF))).
 exists parent;exact Canonical.
Qed.

Theorem typed_name_put graph fuel state i h value returned final handles values :
 NameStores graph(heap state) -> FrontNameTable(heap state)handles values ->
 FrontNameMeaning(heap state)h value -> U h<4294967296 ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"name_put"[i;h]state=Ok(returned,final) ->
 returned=[W 0] /\ locals final=locals state /\ FrontIdFrame(heap state)(heap final) /\
 FrontNameTable(heap final)((wordId i,h)::handles)((wordId i,value)::values).
Proof.
 intros Stores[Table Decoded]Meaning Fits Run.
 destruct(checker_front_id_frame "name_put" fuel[i;h]state returned final
  ltac:(cbn[checkerFrontIdNames In];tauto)Run)as[Locals Frame].
 assert(Preserve:forall old v,FrontNameMeaning(heap state)old v -> FrontNameMeaning(heap final)old v).
 { intros old v Read;exact(typed_id_name_meaning graph(heap state)(heap final)old v Frame Stores Read). }
 destruct(front_decoded_put Syntax.Name(FrontNameMeaning(heap state))(FrontNameMeaning(heap final))
  AguaCheckerSourceProgram fuel "name_put" 64(W 70)(MemoSchema 72(W 64))"nsp_find" "nsp_put"
  state i h value returned final handles values checker_name_put_lookup checker_nsp_find_lookup
  ltac:(rewrite <-checker_nsp_put_growth_definition;exact checker_nsp_put_lookup)
  ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)
  Table Decoded Preserve(Preserve h value Meaning)Fits Run)as[Returned[Restored[Updated Meanings]]].
 split;[exact Returned|split;[exact Restored|split;[exact Frame|split;assumption]]].
Qed.

End AguaLFrontTypedNameFrame.
Print Assumptions AguaLFrontTypedNameFrame.typed_id_name_stores.
Print Assumptions AguaLFrontTypedNameFrame.typed_id_name_slices.
Print Assumptions AguaLFrontTypedNameFrame.typed_name_views_extend.
Print Assumptions AguaLFrontTypedNameFrame.typed_parent_from_heap.
Print Assumptions AguaLFrontTypedNameFrame.typed_name_put.
