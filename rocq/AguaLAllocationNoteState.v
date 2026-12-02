(** A fresh allocation beyond the target/stack workspace retains the exact
    outer empty-stack state, including the derived target representation. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLPrepareUsedMeaning AguaLPrepFrontWriteMeaning
 AguaLHoistFrame AguaLHoistTargetArray AguaLHoistStackArray AguaLHoistNoteState AguaLAllocationFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLPrepareUsedMeaning AguaLPrepFrontWriteMeaning
 AguaLHoistFrame AguaLHoistTargetArray AguaLHoistStackArray AguaLHoistNoteState AguaLAllocationFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLAllocationNoteState.
Local Opaque U W add readWord.
Theorem empty_stack before after target stack total targets:
 AllocationFrame before after->U stack+U total<=U(frontier before)->
 NoteState before target stack total(W 0)targets[]->NoteState after target stack total(W 0)targets[].
Proof.
 intros Frame Below[Geometry Total Targets Stack Count Marks Distinct];constructor;try assumption.
 - destruct Geometry as[Separate[Small Room]];split;[exact Separate|split;[exact Small|]].
   rewrite(hoist_frame_sizes _ _(allocation_hoist _ _ Frame));exact Room.
 - intros position slot Found.
   assert(Bound:(position<List.length targets)%nat)by(apply nth_error_Some;rewrite Found;discriminate).
   assert(Position:U(W(Z.of_nat position))=Z.of_nat position).
   { apply(preparation_index_unsigned total position);rewrite Total;lia. }
   rewrite(allocation_prefix _ _ Frame).
   + exact(Targets position slot Found).
   + destruct Geometry as[Separate[Small Room]];rewrite add_unsigned,Position,Z.mod_small;
     pose proof(U_range target);pose proof(U_range stack);pose proof(U_range total);pose proof(U_range(frontier before));lia.
 - intros position value Found;destruct position;discriminate.
Qed.
End AguaLAllocationNoteState.
Print Assumptions AguaLAllocationNoteState.empty_stack.
