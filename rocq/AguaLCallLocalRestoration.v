(** Restore caller locals after a concrete callee return. Calling contexts
    have no allocated local registers; every stack-local byte is protected
    by the callee's smaller frameTop and the actual CALL push separation. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare AguaL AguaLOperands AguaLCompileContext
  AguaLLocalTarget AguaLLocalState AguaLEvaluationState AguaLFramedState AguaLPhysicalLayout AguaLPhysicalFrame AguaLPhysicalFrameFit
  AguaLStatementPost AguaLPhysicalCallPush AguaLPhysicalCallPost AguaLCallStackPreservation.
Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare AguaLOperands AguaLCompileContext
  AguaLLocalTarget AguaLLocalState AguaLEvaluationState AguaLFramedState AguaLPhysicalLayout AguaLPhysicalFrame AguaLPhysicalFrameFit
  AguaLStatementPost AguaLPhysicalCallPush AguaLPhysicalCallPost AguaLCallStackPreservation.
Set Implicit Arguments.
Module AguaLCallLocalRestoration.
Local Opaque callState.
Theorem call_local_word G c l d u next F budget x : LayoutOk G -> FramedState G c l d F budget ->
  allocation c=nil -> CallRoom G d -> TPost G 0 (callState d next) u -> (x<localsCount c)%nat ->
  load 8 (dmem u) (addr d (localSlot x))=load 8 (dmem d) (addr d (localSlot x)).
Proof.
  intros L State Alloc Room Returned X; apply load_ext; intros b Byte.
  assert (Slot:(x<F)%nat) by (eapply (framed_slots_fit State); [exact X|rewrite Alloc; reflexivity]).
  eapply call_stack_byte_preserved; [exact L|exact Room|exact (tp_memory Returned)| |].
  - eapply fit_local_stack with (x:=x); [exact L|exact (framed_bounds State)|exact (framed_slots_fit State)|exact X|].
    unfold localRegion; rewrite Alloc; exists b; split; [exact Byte|reflexivity].
  - rewrite local_slot_offset,offset_add.
    pose proof (@frame_offset_coordinate G d F (8*x+b) L (framed_bounds State) ltac:(lia)) as Coord.
    pose proof (U_range (regs d RSP)); pose proof (U_range (offset (regs d RSP) (8*x+b))); lia.
Qed.
Theorem call_caller_locals G c l d u next F budget m' : LayoutOk G -> FramedState G c l d F budget ->
  allocation c=nil -> CallRoom G d -> TPost G 0 (callState d next) u ->
  LocalsAt c (AguaL.State m' (AguaL.locals l)) u.
Proof.
  intros L State Alloc Room Returned x X.
  pose proof (evaluation_locals (framed_evaluation State) (x:=x) X) as Before.
  pose proof (@call_return_post G d next u F (framed_bounds State) Room Returned) as Post.
  unfold localValue,localRM in Before|-*; rewrite Alloc in Before|-*; cbn [lookupAlloc operandValue AguaL.locals] in Before|-*.
  assert (Address:addr u (localSlot x)=addr d (localSlot x)) by (rewrite !local_slot_offset,(sp_stack Post); reflexivity).
  rewrite Address,(@call_local_word G c l d u next F budget x L State Alloc Room Returned X); exact Before.
Qed.
Print Assumptions call_caller_locals.
End AguaLCallLocalRestoration.
