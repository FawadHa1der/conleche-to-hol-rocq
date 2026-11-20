(** Expression source IDs use the real dense array and growable sparse memo.
    Their values carry the recursively defined arena meaning. The three leaf
    readers remain explicit, so this interface does not assert their refinement. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLFrontIdFresh AguaLFrontNatIds AguaLFrontSourceIds AguaLFrontDecodedIds AguaLFrontDecodedCalls
 AguaLArenaExprGraph AguaLArenaExprMeaningExtension AguaLArenaProtectedObservations
 AguaLFrontTableFrame AguaLFrontTableStoreFrame.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLFrontIdFresh AguaLFrontNatIds AguaLFrontSourceIds AguaLFrontDecodedIds AguaLFrontDecodedCalls
 AguaLArenaExprGraph AguaLArenaExprMeaningExtension AguaLArenaProtectedObservations
 AguaLFrontTableFrame AguaLFrontTableStoreFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontExprTable.
Definition FrontExprTable names levels lists graph m handles values:=
 FrontSourceTable 66(W 72)(MemoSchema 74(W 68))m handles /\
 DecodedIdTable(FrontExprMeaning names levels lists graph)handles values.
Theorem front_expr_table_fresh names levels lists graph p fuel name findName s i returned final handles values:
 lookup p name=Some(exactFrontIdFresh(W 72)findName)->
 lookup p findName=Some(exactMemoFind(MemoSchema 74(W 68)))->
 FrontExprTable names levels lists graph(heap s)handles values->
 invoke p(exec p fuel)name[i]s=Ok(returned,final)->
 returned=[W 0] /\ final=s /\ table_bound values(wordId i)=false.
Proof.
 intros Fresh Find[Table Decoded]Run.
 exact(front_decoded_fresh Syntax.Expr(FrontExprMeaning names levels lists graph)p fuel name 66(W 72)
 (MemoSchema 74(W 68))findName s i returned final handles values Fresh Find Table Decoded Run).
Qed.
Theorem constructor_expr_table_frame c before after:ConstructorFrame c before after->
 FrontTableFrame 66(W 72)(MemoSchema 74(W 68))before after.
Proof.
 intro Frame;eapply front_table_store_frame;[exact Frame| | | | | | | | | |];destruct c;discriminate.
Qed.
Theorem constructor_expr_source_table c before after handles:
 ConstructorFrame c before after->FrontSourceTable 66(W 72)(MemoSchema 74(W 68))before handles->
 FrontSourceTable 66(W 72)(MemoSchema 74(W 68))after handles.
Proof.
 intros Frame Table;apply front_table_frame_relation with(before:=before);[apply constructor_expr_table_frame with(c:=c);exact Frame|exact Table].
Qed.
End AguaLFrontExprTable.
Print Assumptions AguaLFrontExprTable.front_expr_table_fresh.
Print Assumptions AguaLFrontExprTable.constructor_expr_source_table.
