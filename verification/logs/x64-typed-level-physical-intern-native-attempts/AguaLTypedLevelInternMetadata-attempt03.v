(** Metadata read by the actual successor/max/imax push preludes is the
    projection of the full concrete source LDer.  This follows from full
    LWFAt and the incoming physical LevelStores, including stored leaf
    flags; no metadata equation or readback callback is a premise.

    Source counterpart: ConRon/Arena/Store.lean LStore.derOfView and
    ConAgua/Arena/{Level,Max,Imax}Store.lean hasParam preludes, at pinned
    con-agua 25e131275d8e9df910c725eb770326f10a25a04e.  This projects only
    hasParam.  Source mixHash is NOT identified with physical FNV. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaLArenaHandle
 AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaPairColumnCode
 AguaLArenaLevelGraph AguaLArenaLevelGraphClosed AguaLArenaLevelGraphAppend
 AguaLArenaLevelPhysical AguaLArenaLevelPhysicalMetadata AguaLArenaLevelPhysicalAppend
 AguaLArenaLevelMetadataEquations AguaLArenaLevelStores
 AguaLArenaUniverseListTables AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations
 AguaLArenaTypedLevelRank AguaLArenaTypedLevelOperations AguaLArenaTypedLevelWF
 AguaLArenaTypedLevelProjection AguaLArenaTypedLevelWFProjection
 AguaLArenaTypedLevelInternAppend.
Import ListNotations X64Words X64CompilerBin AguaLArenaHandle
 AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaPairColumnCode
 AguaLArenaLevelGraph AguaLArenaLevelGraphClosed AguaLArenaLevelGraphAppend
 AguaLArenaLevelPhysical AguaLArenaLevelPhysicalMetadata AguaLArenaLevelPhysicalAppend
 AguaLArenaLevelMetadataEquations AguaLArenaLevelStores
 AguaLArenaUniverseListTables AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations
 AguaLArenaTypedLevelRank AguaLArenaTypedLevelOperations AguaLArenaTypedLevelWF
 AguaLArenaTypedLevelProjection AguaLArenaTypedLevelWFProjection
 AguaLArenaTypedLevelInternAppend.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTypedLevelInternMetadata.

Theorem typed_live_heap_flag hashes st rank m h :
 LWFAt hashes st rank -> LevelStores(lStoreGraph st)m -> LLive st h ->
 levelHasParam arenaTagTable m(encode h)=hpWord(lStoreDerived st h).
Proof.
 idtac "ENTER_typed_live_heap_flag".
 intros WF Stores[v View].
 exact(level_view_metadata(lStoreGraph st)m(encode h)(lNodeWords v)
  (hpWord(lStoreDerived st h))(level_stores_observed(lStoreGraph st)m Stores)
  (l_wf_encoded_view hashes st rank h v WF View)).
Qed.

Theorem typed_view_heap_children hashes st rank v :
 LWFAt hashes st rank -> LViewOK st v ->
 NodeChildrenPresent(lStoreGraph st)(lNodeWords v).
Proof.
 idtac "ENTER_typed_view_heap_children".
 intros WF Valid;destruct v as[|u|u v|u v|n];cbn[lNodeWords NodeChildrenPresent];try exact I.
 - exact(l_wf_graph_present hashes st rank u WF
    (lvok_levels st(LSuccView u)Valid u(or_introl eq_refl))).
 - split.
   + exact(l_wf_graph_present hashes st rank u WF
      (lvok_levels st(LMaxView u v)Valid u(or_introl eq_refl))).
   + exact(l_wf_graph_present hashes st rank v WF
      (lvok_levels st(LMaxView u v)Valid v(or_intror(or_introl eq_refl)))).
 - split.
   + exact(l_wf_graph_present hashes st rank u WF
      (lvok_levels st(LIMaxView u v)Valid u(or_introl eq_refl))).
   + exact(l_wf_graph_present hashes st rank v WF
      (lvok_levels st(LIMaxView u v)Valid v(or_intror(or_introl eq_refl)))).
Qed.

Theorem typed_view_heap_metadata hashes st rank m v :
 LWFAt hashes st rank -> LevelStores(lStoreGraph st)m -> LViewOK st v ->
 hpWord(lStoreDerOfView hashes st v)=
 physicalNodeMetadata arenaTagTable m(lNodeWords v).
Proof.
 idtac "ENTER_typed_view_heap_metadata".
 intros WF Stores Valid;destruct v as[|u|u v|u v|n];
 cbn[lStoreDerOfView lNodeWords physicalNodeMetadata hpWord levelHasParameter];try reflexivity.
 - symmetry;exact(typed_live_heap_flag hashes st rank m u WF Stores
    (lvok_levels st(LSuccView u)Valid u(or_introl eq_refl))).
 - rewrite(typed_live_heap_flag hashes st rank m u WF Stores
    (lvok_levels st(LMaxView u v)Valid u(or_introl eq_refl))),
    (typed_live_heap_flag hashes st rank m v WF Stores
    (lvok_levels st(LMaxView u v)Valid v(or_intror(or_introl eq_refl)))).
   symmetry;apply bool_word_or.
 - rewrite(typed_live_heap_flag hashes st rank m u WF Stores
    (lvok_levels st(LIMaxView u v)Valid u(or_introl eq_refl))),
    (typed_live_heap_flag hashes st rank m v WF Stores
    (lvok_levels st(LIMaxView u v)Valid v(or_intror(or_introl eq_refl)))).
   symmetry;apply bool_word_or.
Qed.

Theorem typed_succ_heap_metadata hashes st rank m u :
 LWFAt hashes st rank -> LevelStores(lStoreGraph st)m -> LViewOK st(LSuccView u) ->
 hpWord(lStoreDerOfView hashes st(LSuccView u))=levelHasParam arenaTagTable m(encode u).
Proof.
 idtac "ENTER_typed_succ_heap_metadata".
 intros WF Stores Valid.
 transitivity(hpWord(lStoreDerived st u));[reflexivity|symmetry].
 exact(typed_live_heap_flag hashes st rank m u WF Stores
   (lvok_levels st(LSuccView u)Valid u(or_introl eq_refl))).
Qed.

Theorem typed_max_heap_metadata hashes st rank m u v :
 LWFAt hashes st rank -> LevelStores(lStoreGraph st)m -> LViewOK st(LMaxView u v) ->
 hpWord(lStoreDerOfView hashes st(LMaxView u v))=pairHasParam arenaTagTable m(encode u)(encode v).
Proof.
 idtac "ENTER_typed_max_heap_metadata".
 intros WF Stores Valid.
 unfold pairHasParam.
 rewrite(typed_live_heap_flag hashes st rank m u WF Stores
   (lvok_levels st(LMaxView u v)Valid u(or_introl eq_refl))),
   (typed_live_heap_flag hashes st rank m v WF Stores
   (lvok_levels st(LMaxView u v)Valid v(or_intror(or_introl eq_refl)))).
 cbn[lStoreDerOfView hpWord levelHasParameter];symmetry;apply bool_word_or.
Qed.

Theorem typed_imax_heap_metadata hashes st rank m u v :
 LWFAt hashes st rank -> LevelStores(lStoreGraph st)m -> LViewOK st(LIMaxView u v) ->
 hpWord(lStoreDerOfView hashes st(LIMaxView u v))=pairHasParam arenaTagTable m(encode u)(encode v).
Proof.
 idtac "ENTER_typed_imax_heap_metadata".
 intros WF Stores Valid.
 unfold pairHasParam.
 rewrite(typed_live_heap_flag hashes st rank m u WF Stores
   (lvok_levels st(LIMaxView u v)Valid u(or_introl eq_refl))),
   (typed_live_heap_flag hashes st rank m v WF Stores
   (lvok_levels st(LIMaxView u v)Valid v(or_intror(or_introl eq_refl)))).
 cbn[lStoreDerOfView hpWord levelHasParameter];symmetry;apply bool_word_or.
Qed.

End AguaLTypedLevelInternMetadata.
Print Assumptions AguaLTypedLevelInternMetadata.typed_live_heap_flag.
Print Assumptions AguaLTypedLevelInternMetadata.typed_view_heap_metadata.
