(** End-to-end finite-fuel exit conversion. Both continuation premises of
    the structural theorem are discharged from the actual interpreter. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import AguaL AguaLInlineShift AguaLInlineState AguaLInlineExec AguaLInlineSignals
  AguaLInlineConvert AguaLInlineConversionPost AguaLInlineConversionCorrect.
Import ListNotations AguaL AguaLInlineShift AguaLInlineState AguaLInlineExec AguaLInlineSignals
  AguaLInlineConvert AguaLInlineConversionPost AguaLInlineConversionCorrect.
Set Implicit Arguments.
Module AguaLInlineConversionExec.
Theorem convert_exec_correct p q fuel o caller xs c continuation target s t :
  (forall x,In x xs -> x<o) -> convert o xs c continuation=Some target -> ShiftFrame o caller s t ->
  Converted o caller xs (exec q fuel continuation) (exec p fuel c s) (exec q fuel target t).
Proof.
  intros Low Code Rel; destruct fuel as [|fuel]; [reflexivity|].
  cbn [exec]; eapply convert_step_correct; [| |exact Low|exact Code|exact Rel].
  - intros a b u v Shift Frame; eapply shift_exec_correct; eassumption.
  - apply exec_allowed_signal.
Qed.
Print Assumptions convert_exec_correct.
End AguaLInlineConversionExec.
