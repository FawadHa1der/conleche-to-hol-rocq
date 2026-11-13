(** Actual graph visibility derives the fixed-width bounds needed by packed
    constructors; these bounds are not additional semantic assumptions. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaLevelGraph AguaLArenaLevelGraphView
  AguaLArenaLevelGraphClosed AguaLArenaLevelDenotation AguaLArenaLevelMetadataSemantics.
Import X64Words AguaLArenaLevelGraph AguaLArenaLevelGraphView AguaLArenaLevelGraphClosed
  AguaLArenaLevelDenotation AguaLArenaLevelMetadataSemantics.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelDenotationBounds.
Theorem level_present_bound graph h : LevelPresent graph h -> U h<4294967296.
Proof. intros [node [d View]]; exact (level_view_fit graph h node d View). Qed.
Theorem level_denotes_bound N names graph h a : LevelDenotes N names graph h a -> U h<4294967296.
Proof. intro D; apply level_present_bound with (graph:=graph); exact (level_denotes_view N names graph h a D). Qed.
Print Assumptions level_denotes_bound.
End AguaLArenaLevelDenotationBounds.
