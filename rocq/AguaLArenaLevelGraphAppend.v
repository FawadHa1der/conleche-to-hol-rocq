(** Logical append for each of the five exact level record forms. These
    operations use the same table push as the actual intern model proofs. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaPairFind
  AguaLArenaLevelGraph AguaLArenaLevelTableExtension AguaLArenaLevelGraphExtension.
Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaPairFind
  AguaLArenaLevelGraph AguaLArenaLevelTableExtension AguaLArenaLevelGraphExtension.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelGraphAppend.
Definition LevelRowsSized rows :=
  List.length (derived (zeroRows rows))=List.length (nodes (zeroRows rows)) /\
  List.length (derived (succRows rows))=List.length (nodes (succRows rows)) /\
  List.length (derived (maxRows rows))=List.length (nodes (maxRows rows)) /\
  List.length (derived (imaxRows rows))=List.length (nodes (imaxRows rows)) /\
  List.length (derived (paramRows rows))=List.length (nodes (paramRows rows)).
Definition LevelGraphSized graph := LevelRowsSized (persistentLevels graph) /\ LevelRowsSized (scratchLevels graph).
Definition pushLevelRows rows node d h := match node with
| NodeZero=>LevelTables (push (fun _ _=>true) (zeroRows rows) tt d h)
    (succRows rows) (maxRows rows) (imaxRows rows) (paramRows rows)
| NodeSucc u=>LevelTables (zeroRows rows) (push eqb (succRows rows) u d h)
    (maxRows rows) (imaxRows rows) (paramRows rows)
| NodeMax u v=>LevelTables (zeroRows rows) (succRows rows)
    (push pairEq (maxRows rows) (u,v) d h) (imaxRows rows) (paramRows rows)
| NodeIMax u v=>LevelTables (zeroRows rows) (succRows rows) (maxRows rows)
    (push pairEq (imaxRows rows) (u,v) d h) (paramRows rows)
| NodeParam n=>LevelTables (zeroRows rows) (succRows rows) (maxRows rows)
    (imaxRows rows) (push eqb (paramRows rows) n d h)
end.
Definition appendLevelGraph graph (scratch:bool) node d h :=
  if scratch then LevelGraph (persistentLevels graph) (pushLevelRows (scratchLevels graph) node d h) (levelScratchOpen graph)
  else LevelGraph (pushLevelRows (persistentLevels graph) node d h) (scratchLevels graph) (levelScratchOpen graph).
Local Opaque U W.
Theorem push_level_rows_extend rows node d h : LevelRowsSized rows ->
  LevelRowsExtend rows (pushLevelRows rows node d h).
Proof.
  intros [Z [S [M [I P]]]]; destruct node; constructor;
    cbn [pushLevelRows zeroRows succRows maxRows imaxRows paramRows];
    try apply table_rows_extend_refl; apply table_rows_extend_push; assumption.
Qed.
Theorem push_level_rows_sized rows node d h : LevelRowsSized rows ->
  LevelRowsSized (pushLevelRows rows node d h).
Proof.
  intros Size; destruct node; unfold LevelRowsSized in *;
    cbn [pushLevelRows zeroRows succRows maxRows imaxRows paramRows push nodes derived];
    rewrite !app_length; cbn [List.length]; lia.
Qed.
Theorem append_level_graph_extend graph scratch node d h : LevelGraphSized graph ->
  LevelGraphExtend graph (appendLevelGraph graph scratch node d h).
Proof.
  intros [P S]; destruct scratch; unfold LevelGraphExtend,appendLevelGraph;
    cbn [levelScratchOpen persistentLevels scratchLevels]; split; [reflexivity| |reflexivity|];
    split; try apply level_rows_extend_refl; now apply push_level_rows_extend.
Qed.
Theorem append_level_graph_sized graph scratch node d h : LevelGraphSized graph ->
  LevelGraphSized (appendLevelGraph graph scratch node d h).
Proof.
  intros [P S]; destruct scratch; unfold LevelGraphSized,appendLevelGraph;
    cbn [persistentLevels scratchLevels]; split; try assumption; now apply push_level_rows_sized.
Qed.
Theorem empty_level_graph_sized : LevelGraphSized emptyLevelGraph.
Proof. repeat split; reflexivity. Qed.
Print Assumptions append_level_graph_extend.
End AguaLArenaLevelGraphAppend.
