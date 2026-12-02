(** Ordered workspace notes retain both memo relations and every observed
    expression, so the next actual child starts in the same traversal state. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLHoistExecutionState
 AguaLHoistExprFrame AguaLHoistNotesFold.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLHoistExecutionState AguaLHoistNotesFold.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistNotesReady.
Theorem ready graph nameTable table seen keys index current target stack count m:
 Ready graph nameTable table seen m->
 Ready graph nameTable table seen(snd(notes nameTable index current target stack keys count m)).
Proof.
 intros[Seen[Meaning[Names Graph]]];split.
 - apply(AguaLHoistNotesFold.memo(MemoSchema 75(W 73)));[discriminate|exact Seen].
 - split;[exact Meaning|split].
   + apply(AguaLHoistNotesFold.memo(MemoSchema 76(W 75)));[discriminate|exact Names].
   + apply(AguaLHoistExprFrame.observed graph m);[apply AguaLHoistNotesFold.frame|exact Graph].
Qed.
End AguaLHoistNotesReady.
Print Assumptions AguaLHoistNotesReady.ready.
