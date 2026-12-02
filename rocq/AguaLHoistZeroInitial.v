(** The actual zeroed target slice supplies the complete initial state of
    the outer operation scan, including its empty stack and target bound. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import SourceHoistIndex SourceHoistTargetBounds X64Words AguaL AguaLArenaMemory
 AguaLRomNamesPins AguaLPrepFrontWriteMeaning AguaLHoistZero AguaLHoistZeroFrame AguaLHoistZeroPreserve
 AguaLHoistTargetZero AguaLHoistNoteState AguaLHoistStackArray AguaLHoistEnvironment AguaLHoistExecutionState
 AguaLHoistOperationState AguaLHoistPinNamesFrame AguaLAllocationFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLRomNamesPins AguaLPrepFrontWriteMeaning
 AguaLHoistZero AguaLHoistZeroFrame AguaLHoistNoteState AguaLHoistStackArray AguaLHoistEnvironment
 AguaLHoistExecutionState AguaLHoistOperationState AguaLAllocationFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistZeroInitial.
Local Opaque U W add readWord.
Theorem initial names levels lists graph nameTable pins order target stack total declarations table seen m:
 Environment names levels lists graph nameTable(SourceHoistIndex.build declarations)order target total declarations m->
 Ready graph nameTable table seen m->NamesPinned m(W 1)pins->
 PreparationWorkspace m target stack total->U stack+U total<=U(frontier m)->
 Retained names levels lists graph nameTable pins order target stack total declarations 0
  (repeat None(List.length declarations))table seen(hoistZeroMemory m target(W 0)(List.length declarations)).
Proof.
 intros Env Ready Pins Geometry Frontier.
 pose proof(environment_total _ _ _ _ _ _ _ _ _ _ _ Env)as Total.
 pose proof(AguaLHoistZeroPreserve.frame(List.length declarations)m target(W 0))as Frame.
 constructor.
 - exact(AguaLHoistEnvironment.frame names levels lists graph nameTable(SourceHoistIndex.build declarations)
    order target stack total declarations m _ Env Frame
    (AguaLHoistZeroPreserve.outside(List.length declarations)m target stack total Geometry Total)).
 - exact(AguaLHoistZeroPreserve.ready(List.length declarations)graph nameTable table seen m target(W 0)Ready).
 - constructor.
   + destruct Geometry as[Separate[Small Room]];split;[exact Separate|split;[exact Small|]].
     rewrite hoist_zero_sizes;exact Room.
   + rewrite repeat_length;exact Total.
   + apply AguaLHoistTargetZero.initialized;destruct Geometry as[Separate[Small Room]];pose proof(U_range total);lia.
   + intros position value Found;destruct position;discriminate.
   + reflexivity.
   + intros position Member;contradiction.
   + constructor.
 - exact(AguaLHoistPinNamesFrame.ordered names m _(W 1)pins
    (environment_names _ _ _ _ _ _ _ _ _ _ _ Env)Frame
    (AguaLHoistZeroPreserve.arrays(List.length declarations)m target(W 0)(tier0 128)ltac:(discriminate))Pins).
 - unfold frontier;rewrite AguaLHoistZeroPreserve.control;exact Frontier.
 - apply SourceHoistTargetBounds.none_below.
Qed.
End AguaLHoistZeroInitial.
Print Assumptions AguaLHoistZeroInitial.initial.
