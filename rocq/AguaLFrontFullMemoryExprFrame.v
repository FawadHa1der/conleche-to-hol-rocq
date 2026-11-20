(** Complete concrete expression-ID meanings survive arena graph extensions
    when the actual dense/sparse ID storage is preserved. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaMemoLayout AguaLArenaNameStores AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
 AguaLArenaExprGraph AguaLArenaExprBvarExtension AguaLFrontTableFrame AguaLFrontExprTable AguaLFrontFullMemoryExprTable.
Import X64Words AguaLArenaMemoLayout AguaLArenaNameStores AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
 AguaLArenaExprGraph AguaLArenaExprBvarExtension AguaLFrontTableFrame AguaLFrontExprTable AguaLFrontFullMemoryExprTable.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontFullMemoryExprFrame.
Theorem full_memory_expr_table_frame names levels lists lists' graph graph' m final handles values:
 NameStores names m->NameStores names final->UniverseListsObserved lists m->UniverseListsObserved lists' final->
 UniverseListViewsExtend lists lists'->ExprViewsExtend graph graph'->
 FrontTableFrame 66(W 72)(MemoSchema 74(W 68))m final->
 FrontFullMemoryExprTable levels graph m handles values->FrontFullMemoryExprTable levels graph' final handles values.
Proof.
 intros Before After Obs Obs' Lists Exprs Frame[nf[lf[Table Decoded]]];exists nf,lf;split.
 - exact(front_table_frame_relation _ _ _ _ _ _ Frame Table).
 - exact(full_memory_expr_decoded_extend names levels lists lists' graph graph' m final nf lf nf lf handles values
 Before After Obs Obs' Lists Exprs(Nat.le_refl _)(Nat.le_refl _)Decoded).
Qed.
End AguaLFrontFullMemoryExprFrame.
Print Assumptions AguaLFrontFullMemoryExprFrame.full_memory_expr_table_frame.
