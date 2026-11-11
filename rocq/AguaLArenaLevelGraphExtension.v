(** Extension of the five concrete finite tables preserves successful
    graph views, including their derived metadata and exact handle guards. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaColumns
  AguaLArenaLevelGraph AguaLArenaLevelTableExtension.
Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaColumns
  AguaLArenaLevelGraph AguaLArenaLevelTableExtension.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelGraphExtension.
Record LevelRowsExtend before after : Prop := {
  zero_rows_extend : TableRowsExtend unit (handle LevelKind) word (W 0) (zeroRows before) (zeroRows after);
  succ_rows_extend : TableRowsExtend word (handle LevelKind) word (W 0) (succRows before) (succRows after);
  max_rows_extend : TableRowsExtend (word*word) (handle LevelKind) word (W 0) (maxRows before) (maxRows after);
  imax_rows_extend : TableRowsExtend (word*word) (handle LevelKind) word (W 0) (imaxRows before) (imaxRows after);
  param_rows_extend : TableRowsExtend word (handle LevelKind) word (W 0) (paramRows before) (paramRows after)
}.
Definition LevelGraphExtend before after :=
  levelScratchOpen after=levelScratchOpen before /\
  LevelRowsExtend (persistentLevels before) (persistentLevels after) /\
  LevelRowsExtend (scratchLevels before) (scratchLevels after).
Definition LevelViewsExtend before after := forall h node d,
  levelView before h=Some (node,d) -> levelView after h=Some (node,d).
Local Opaque U W.
Theorem level_node_extend before after g i node d : LevelRowsExtend before after ->
  levelNodeAt before g i=Some (node,d) -> levelNodeAt after g i=Some (node,d).
Proof.
  intros Ext View; unfold levelNodeAt in *; destruct (g =? 0).
  - destruct (nth_error (nodes (zeroRows before)) i) as [x|] eqn:Row; [|discriminate].
    destruct (zero_rows_extend before after Ext i x Row) as [At _]; rewrite At; exact View.
  - destruct (g =? 1).
    + destruct (nth_error (nodes (succRows before)) i) as [x|] eqn:Row; [|discriminate].
      destruct (succ_rows_extend before after Ext i x Row) as [At D]; rewrite At,D; exact View.
    + destruct (g =? 2).
      * destruct (nth_error (nodes (maxRows before)) i) as [[a b]|] eqn:Row; [|discriminate].
        destruct (max_rows_extend before after Ext i (a,b) Row) as [At D]; rewrite At,D; exact View.
      * destruct (g =? 3).
        -- destruct (nth_error (nodes (imaxRows before)) i) as [[a b]|] eqn:Row; [|discriminate].
           destruct (imax_rows_extend before after Ext i (a,b) Row) as [At D]; rewrite At,D; exact View.
        -- destruct (g =? 4); [|discriminate].
           destruct (nth_error (nodes (paramRows before)) i) as [x|] eqn:Row; [|discriminate].
           destruct (param_rows_extend before after Ext i x Row) as [At _]; rewrite At; exact View.
Qed.
Theorem level_graph_views_extend before after : LevelGraphExtend before after -> LevelViewsExtend before after.
Proof.
  intros [Open [P S]] h node d View; unfold levelView in *; rewrite Open.
  destruct (U h <? hmodulus); [|discriminate].
  destruct (negb (isWide (@decode LevelKind h)) &&
    ((tier (@decode LevelKind h) =? 0) || levelScratchOpen before)); [|discriminate].
  unfold levelRowsAt in *; destruct (tier (@decode LevelKind h) =? 0).
  - eapply level_node_extend; [exact P|exact View].
  - eapply level_node_extend; [exact S|exact View].
Qed.
Theorem level_rows_extend_refl rows : LevelRowsExtend rows rows.
Proof. constructor; apply table_rows_extend_refl. Qed.
Print Assumptions level_graph_views_extend.
End AguaLArenaLevelGraphExtension.
