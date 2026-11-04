(** Continuation rule for real CALL, including callees that may return,
    abort, or exhaust resources. The next state includes the concrete push. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64CallHoare.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64CallHoare.
Set Implicit Arguments.
Module X64CallContinuation.
Theorem call_continuation prog (h:Host prog) k name d K :
  Segment prog k [Instruction (Call name)] ->
  (exists old,load 8 (dmem d) (callSP d)=Some old) ->
  Eventually (hostExecutable h) K
    (State (callState d (addrOf h (Datatypes.S k))) (labels (hostExecutable h) name)) ->
  Eventually (hostExecutable h) K (State d (addrOf h k)).
Proof.
  intros Site [old Owned] Continue; eapply ev_call; [eapply segment_instruction; exact Site|exact Owned|exact Continue].
Qed.
Print Assumptions call_continuation.
End X64CallContinuation.
