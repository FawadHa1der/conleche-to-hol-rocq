(** Concrete target/stack state, including the derived-capacity invariant. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLPrepFrontWriteMeaning
 SourceHoistStackBounds AguaLHoistTargetArray AguaLHoistStackArray AguaLHoistSeenOnly.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLPrepFrontWriteMeaning
 AguaLHoistTargetArray AguaLHoistStackArray AguaLHoistSeenOnly.
Unset Implicit Arguments.
Module AguaLHoistNoteState.
Record NoteState m target stack total count targets entries:Prop:={
 state_workspace:PreparationWorkspace m target stack total;
 state_total:U total=Z.of_nat(List.length targets);
 state_targets:TargetArray m target targets;
 state_stack:StackArray m stack entries;
 state_count:U count=Z.of_nat(List.length entries);
 state_marked:SourceHoistStackBounds.Marked targets entries;
 state_distinct:NoDup entries
}.
Theorem seen_frame before after target stack total count targets entries:
 SeenOnly before after->NoteState before target stack total count targets entries->NoteState after target stack total count targets entries.
Proof.
 intros Frame[Geometry Total Targets Stack Count Marks Distinct];constructor;try assumption.
 - destruct Geometry as[Separate[Small Room]];split;[exact Separate|split;[exact Small|]].
   rewrite(seen_sizes _ _ Frame);exact Room.
 - intros position slot Found;rewrite(AguaLHoistSeenOnly.workspace _ _ _ Frame);exact(Targets position slot Found).
 - intros position value Found;rewrite(AguaLHoistSeenOnly.workspace _ _ _ Frame);exact(Stack position value Found).
Qed.
End AguaLHoistNoteState.
Print Assumptions AguaLHoistNoteState.seen_frame.
