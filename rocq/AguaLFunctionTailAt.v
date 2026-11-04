(** Complete function suffix refinement in a fixed compiled program. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64 X64Layout AguaL AguaLFunctionReturnContract.
Import X64 X64Layout AguaLFunctionReturnContract.
Set Implicit Arguments.
Module AguaLFunctionTailAt.
Definition FunctionTailRefinesAt prog (h:Host prog) G c p fuel l d fd target := forall k K,
  Segment prog k (functionTail c fd) ->
  FunctionExitConts G c (AguaLPhysicalEpilogue.AguaLPhysicalEpilogue.physicalFunctionFrame fd) d
    (AguaL.exec p fuel (AguaL.body fd) l) h target K ->
  Eventually (hostExecutable h) K (State d (addrOf h k)).
End AguaLFunctionTailAt.
