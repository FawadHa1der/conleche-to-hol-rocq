(** The full sort store, including its has-parameter column, survives the
    anonymous-name/zero constructors and name/level source-ID writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaHandle
 AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaColumnWordRelation AguaLArenaExprGraph
 AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaConstructorReadFrame
 AguaLArenaReadFrameStores AguaLFrontIdFrame.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaHandle
 AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaColumnWordRelation AguaLArenaExprGraph
 AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaConstructorReadFrame
 AguaLArenaReadFrameStores AguaLFrontIdFrame.
Unset Implicit Arguments.
Module AguaLArenaSortStoreFrames.
Definition SortStore graph m:=WordColumnStore word ExprKind(constructorSchema CSort)59(W 0)(fun d=>d)fnvWord
 m(exprScratchOpen graph)(sortRows(persistentExprs graph))(sortRows(scratchExprs graph)).
Theorem sort_store_nullary c graph m mf:(c=CAnon \/ c=CZero)->ConstructorFrame c m mf->SortStore graph m->SortStore graph mf.
Proof.
 intros Which Frame Store;unfold SortStore in *;apply read_framed_word_column with(m:=m).
 - apply constructor_read_frame with(c:=c);[destruct Which;subst c;discriminate|exact Frame].
 - intro t;destruct Which;subst c;apply(frame_arrays _ _ _ _ _ Frame);try discriminate;
   intro E;apply(f_equal arr)in E;discriminate.
 - exact Store.
Qed.
Theorem sort_store_front_id graph m mf:FrontIdFrame m mf->SortStore graph m->SortStore graph mf.
Proof.
 intros Frame Store;unfold SortStore in *;apply read_framed_word_column with(m:=m).
 - apply front_id_store_frame;exact Frame.
 - intro t;apply(front_id_arrays _ _ Frame).
   + unfold FrontIdArray;cbn[In arr tierA];intuition discriminate.
   + intro E;apply(f_equal arr)in E;discriminate.
 - exact Store.
Qed.
End AguaLArenaSortStoreFrames.
Print Assumptions AguaLArenaSortStoreFrames.sort_store_nullary.
Print Assumptions AguaLArenaSortStoreFrames.sort_store_front_id.
