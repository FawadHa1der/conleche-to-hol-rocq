(** A callee's protected-memory post preserves every caller stack byte at
    or above the old caller RSP. This is stronger than the final caller
    SPost and is used to reconstruct caller locals after a real return. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64CallHoare AguaLPhysicalLayout AguaLProtectedMemory AguaLStatementPost
  AguaLPhysicalCallPush AguaLPhysicalCallPost.
Import X64Words X64 X64CallHoare AguaLPhysicalLayout AguaLProtectedMemory AguaLStatementPost
  AguaLPhysicalCallPush AguaLPhysicalCallPost.
Set Implicit Arguments.
Module AguaLCallStackPreservation.
Local Opaque callState.
Theorem call_stack_byte_preserved G d next u q : LayoutOk G -> CallRoom G d ->
  Pres G (frameTop (callState d next) 0) (dmem (callState d next)) (dmem u) ->
  InStack G (Z.to_nat (U q)) -> (U (regs d RSP)<=U q)%Z -> dmem u q=dmem d q.
Proof.
  intros L Room Memory Stack Above.
  assert (Same:dmem u q=dmem (callState d next) q).
  { apply (pres_outside Memory); unfold WritableAddress,Writable; intros [[Low High]|[Array|[Result|Global]]].
    - pose proof (@call_top_le G d next 0 Room) as Top; unfold frameTop in Top,High.
      pose proof (U_range (regs d RSP)); pose proof (U_range q); lia.
    - exact (@layout_stack_array G L _ Stack Array).
    - exact (@layout_table_stack G L _ (result_in_table Result) Stack).
    - exact (@layout_table_stack G L _ (global_in_table Global) Stack). }
  rewrite Same; eapply call_preserves_above; [exact Room|exact Above].
Qed.
Print Assumptions call_stack_byte_preserved.
End AguaLCallStackPreservation.
