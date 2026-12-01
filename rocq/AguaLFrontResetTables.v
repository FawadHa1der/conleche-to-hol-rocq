(** Complete dense-plus-sparse source-ID reset for arbitrary retained
    frontend tables; all stale allocated payloads are allowed to remain. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Frontend X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout
 AguaLArenaMemoFrameRelation AguaLFrontIdSparseRelation AguaLFrontTableRelation AguaLFrontSourceIds
 AguaLFrontResetCode AguaLFrontResetCalls AguaLFrontResetTable AguaLFrontResetFrame
 AguaLFrontResetSparse AguaLFrontResetCounters.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout
 AguaLArenaMemoFrameRelation AguaLFrontIdSparseRelation AguaLFrontTableRelation AguaLFrontSourceIds
 AguaLFrontResetCode AguaLFrontResetCalls AguaLFrontResetTable AguaLFrontResetFrame
 AguaLFrontResetSparse AguaLFrontResetCounters.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontResetTables.
Theorem reset_source_tables m names levels exprs:
 FrontSourceTable 64(W 70)(MemoSchema 72(W 64))m names->
 FrontSourceTable 65(W 71)(MemoSchema 73(W 66))m levels->
 FrontSourceTable 66(W 72)(MemoSchema 74(W 68))m exprs->
 ResetSparseAccepted(frontResetPrefix m)->
 FrontSourceTable 64(W 70)(MemoSchema 72(W 64))(frontResetMemory m)[]/\
 FrontSourceTable 65(W 71)(MemoSchema 73(W 66))(frontResetMemory m)[]/\
 FrontSourceTable 66(W 72)(MemoSchema 74(W 68))(frontResetMemory m)[].
Proof.
 intros [NS NC NP ND [nt [NMemo NA]]] [LS LC LP LD [lt [LMemo LA]]] [ES EC EP ED [et [EMemo EA]]] Accepted.
 assert(NPrefix:FrontSparseRelation(MemoSchema 72(W 64))(frontResetPrefix m)nt).
 { eapply memo_frame_relation;[apply reset_prefix_memo;discriminate|intros w v Value;exact Value|exact NMemo]. }
 assert(LPrefix:FrontSparseRelation(MemoSchema 73(W 66))(frontResetPrefix m)lt).
 { eapply memo_frame_relation;[apply reset_prefix_memo;discriminate|intros w v Value;exact Value|exact LMemo]. }
 assert(EPrefix:FrontSparseRelation(MemoSchema 74(W 68))(frontResetPrefix m)et).
 { eapply memo_frame_relation;[apply reset_prefix_memo;discriminate|intros w v Value;exact Value|exact EMemo]. }
 destruct(reset_sparse_empty(frontResetPrefix m)nt lt et NPrefix LPrefix EPrefix Accepted)as[NEmpty[LEmpty EEmpty]].
 split;[|split];apply front_reset_empty_table.
 - rewrite reset_arrays by discriminate;exact NS.
 - rewrite reset_size;exact NC.
 - apply reset_dense_zero;[simpl;auto|apply Z.ltb_lt;exact NC].
 - exact NEmpty.
 - rewrite reset_arrays by discriminate;exact LS.
 - rewrite reset_size;exact LC.
 - apply reset_dense_zero;[simpl;auto|apply Z.ltb_lt;exact LC].
 - exact LEmpty.
 - rewrite reset_arrays by discriminate;exact ES.
 - rewrite reset_size;exact EC.
 - apply reset_dense_zero;[simpl;auto|apply Z.ltb_lt;exact EC].
 - exact EEmpty.
Qed.
End AguaLFrontResetTables.
Print Assumptions AguaLFrontResetTables.reset_source_tables.
