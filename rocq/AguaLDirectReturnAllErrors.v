(** retDirect evaluates the tail before the first expression. Whichever
    source expression fails, that exact order still reaches ca_error; no
    source evaluation-order assumption is substituted for machine execution. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64 X64Hoare X64ExitHoare AguaL AguaLTemps AguaLGenErrorContract AguaLCompileContext AguaLCompileValues
  AguaLValueRefinement AguaLDirectReturnContract AguaLDirectReturnCorrect AguaLDirectReturnErrors AguaLDirectReturnFinish AguaLReturnInitial.
Import ListNotations X64 X64Hoare X64ExitHoare AguaLTemps AguaLGenErrorContract AguaLCompileContext AguaLCompileValues
  AguaLValueRefinement AguaLDirectReturnContract AguaLDirectReturnCorrect AguaLDirectReturnErrors AguaLDirectReturnFinish AguaLReturnInitial.
Set Implicit Arguments.
Module AguaLDirectReturnAllErrors.
Theorem directReturnCode_error_from_pre c w l d first es err budget : retOk (allocation c) (first::es) (resultCount c)=true ->
  AguaL.evalArgs (first::es) l=AguaL.Error err -> DirectPre c w l d first es (pool c) 1 budget -> Analysis (genContext c) l ->
  Exits (directReturnCode c first es (resultCount c)) "ca_error"%string (fun t=>t=d).
Proof.
  intros Selected Error P Analysis; unfold directReturnCode; destruct (AguaL.evalArgs es l) as [vs|tailErr] eqn:Tail.
  - cbn [AguaL.evalArgs] in Error; destruct (AguaL.evalE first l) as [v|headErr] eqn:Head; cbn [AguaL.bind] in Error.
    + rewrite Tail in Error; discriminate.
    + eapply exits_prefix; [eapply retRegs_correct; [exact Tail|exact P]|].
      intros ds Rest; apply exits_suffix.
      pose proof (@valRax_refines c w l first (without RAX (retFree (pool c) 1 es)) ds budget
        (direct_final_rax_pre (direct_finished Rest)) Analysis) as Rax; rewrite Head in Rax; exact (proj2 Rax).
  - apply exits_suffix; eapply retRegs_error; [exact Tail|exact P|exact Analysis].
Qed.
Theorem directReturnCode_error c w l d first es err budget : retOk (allocation c) (first::es) (resultCount c)=true ->
  AguaL.evalArgs (first::es) l=AguaL.Error err -> ReturnAllPre c w l d (first::es) budget -> Analysis (genContext c) l ->
  Exits (directReturnCode c first es (resultCount c)) "ca_error"%string (fun t=>t=d).
Proof.
  intros Selected Error P Analysis; eapply directReturnCode_error_from_pre;
    [exact Selected|exact Error|eapply direct_initial; [exact P|exact Selected]|exact Analysis].
Qed.
Print Assumptions directReturnCode_error_from_pre.
Print Assumptions directReturnCode_error.
End AguaLDirectReturnAllErrors.
