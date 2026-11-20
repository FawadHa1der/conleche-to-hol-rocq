(** Physical expression state needed by source bvar acceptance is preserved
    by other constructors and by the actual name/level frontend ID footprint. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaMemoLayout AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaPool AguaLArenaProtectedObservations
 AguaLArenaReadFrameStores AguaLArenaConstructorReadFrame AguaLArenaExprGraph AguaLArenaExprObservation
 AguaLArenaExprReadFrame AguaLArenaExprOtherObserved AguaLFrontSourceIds AguaLFrontTableFrame AguaLFrontExprTable AguaLFrontIdFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaMemoLayout AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaPool AguaLArenaProtectedObservations
 AguaLArenaReadFrameStores AguaLArenaConstructorReadFrame AguaLArenaExprGraph AguaLArenaExprObservation
 AguaLArenaExprReadFrame AguaLArenaExprOtherObserved AguaLFrontSourceIds AguaLFrontTableFrame AguaLFrontExprTable AguaLFrontIdFrame.
Unset Implicit Arguments.
Module AguaLFrontExprReady.
Definition ExprReady graph handles m:=ExprObserved graph m /\
 WordStore word ExprKind(constructorSchema CBVar)fnvWord m(exprScratchOpen graph)
 (bvarRows(persistentExprs graph))(bvarRows(scratchExprs graph)) /\
 FrontSourceTable 66(W 72)(MemoSchema 74(W 68))m handles.
Theorem expr_ready_constructor c graph handles m mf:constructorKind c<>ExprKind->ConstructorFrame c m mf->
 ExprReady graph handles m->ExprReady graph handles mf.
Proof.
 intros Kind Frame[Observed[Store Table]];split.
 - apply other_expr_observed with(c:=c)(m:=m);assumption.
 - split.
   + apply read_framed_word_store with(m:=m);[apply constructor_read_frame with(c:=c);[intro E;subst c;apply Kind;reflexivity|exact Frame]|exact Store].
   + apply constructor_expr_source_table with(c:=c)(before:=m);assumption.
Qed.
Theorem name_level_id_expr_table m mf:FrontIdFrame m mf->FrontTableFrame 66(W 72)(MemoSchema 74(W 68))m mf.
Proof.
 intros Frame;constructor.
 - apply(front_id_arrays _ _ Frame);[unfold FrontIdArray;cbn[In arr tier0];intuition discriminate|discriminate].
 - apply(front_id_control _ _ Frame);unfold FrontIdCounter;cbn[In];intuition discriminate.
 - split.
   + apply(front_id_arrays _ _ Frame);[unfold FrontIdArray;cbn[In arr tier0 memoArray];intuition discriminate|discriminate].
   + split;[apply(front_id_control _ _ Frame);unfold FrontIdCounter;cbn[In memoControl];intuition discriminate|apply(front_id_sizes _ _ Frame)].
Qed.
Theorem expr_ready_name_level_id graph handles m mf:FrontIdFrame m mf->ExprReady graph handles m->ExprReady graph handles mf.
Proof.
 intros Frame[Observed[Store Table]];split.
 - apply expr_observed_read_frame with(m:=m).
   + intro c;apply front_id_store_frame;exact Frame.
   + intro address;unfold poolRead,readWord;rewrite(front_id_arrays m mf Frame(tierA 0(poolTier address)));[reflexivity| |].
     * unfold FrontIdArray;cbn[arr tierA In];intuition discriminate.
     * intro Same;apply(f_equal arr)in Same;discriminate.
   + exact Observed.
 - split.
   + apply read_framed_word_store with(m:=m);[apply front_id_store_frame;exact Frame|exact Store].
   + apply front_table_frame_relation with(before:=m);[apply name_level_id_expr_table;exact Frame|exact Table].
Qed.
End AguaLFrontExprReady.
Print Assumptions AguaLFrontExprReady.expr_ready_constructor.
Print Assumptions AguaLFrontExprReady.expr_ready_name_level_id.
