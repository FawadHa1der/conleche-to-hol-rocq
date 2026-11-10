(** Renamed call-free loops execute with the same source fuel, including
    exhaustion and all explicit errors. No loop simulation is assumed. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import AguaL AguaLInlineShift AguaLInlineState AguaLInlineStep.
Import AguaL AguaLInlineShift AguaLInlineState AguaLInlineStep.
Set Implicit Arguments.
Module AguaLInlineExec.
Theorem shift_exec_correct p q fuel o caller :
  forall c inLoop d s t,shiftStmt o inLoop c=Some d -> ShiftFrame o caller s t ->
  ShiftResult o caller (exec p fuel c s) (exec q fuel d t).
Proof.
  induction fuel as [|fuel IH]; intros c inLoop d s t Shift Rel; [reflexivity|].
  cbn [exec]; eapply shift_step_correct; [|exact Shift|exact Rel].
  intros a b u v E R; eapply IH; eassumption.
Qed.
Print Assumptions shift_exec_correct.
End AguaLInlineExec.
