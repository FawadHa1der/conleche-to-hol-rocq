(** All retRegs/directReturn failures follow the emitted tail-first order
    and preserve the full temporary error frame through prior successes. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64FullFrame X64FullExit X64Ownership AguaL AguaLTemps AguaLGenErrorContract
  AguaLGenInto AguaLCompileExpr AguaLCompileContext AguaLCompileValues AguaLValueRefinement AguaLValueErrorFrames AguaLDirectReturnFacts
  AguaLDirectReturnContract AguaLDirectReturnCorrect AguaLDirectReturnFinish AguaLReturnInitial AguaLReturnWorkFrames.
Import ListNotations X64Words X64 X64Hoare X64Frames X64FullFrame X64FullExit X64Ownership AguaLTemps AguaLGenErrorContract
  AguaLGenInto AguaLCompileExpr AguaLCompileContext AguaLCompileValues AguaLValueRefinement AguaLValueErrorFrames AguaLDirectReturnFacts
  AguaLDirectReturnContract AguaLDirectReturnCorrect AguaLDirectReturnFinish AguaLReturnInitial AguaLReturnWorkFrames.
Set Implicit Arguments.
Module AguaLDirectReturnErrorFrames.
Theorem retRegs_error_frame es : forall c w l d first fr i budget err,
  AguaL.evalArgs es l=AguaL.Error err -> DirectPre c w l d first es fr i budget -> Analysis (genContext c) l ->
  FullExits (retRegs c fr i es) "ca_error"%string (returnWork c) (directMemory c d budget) d.
Proof.
  induction es as [|e es IH]; intros c w l d first fr i budget err Error P Analysis; cbn [AguaL.evalArgs] in Error; [discriminate|].
  destruct (AguaL.evalE e l) as [v|ee] eqn:E; cbn [AguaL.bind] in Error; cbn [retRegs].
  - destruct (AguaL.evalArgs es l) as [vs|ee] eqn:Es; [discriminate|]. inversion Error; subst ee.
    eapply full_exits_prefix; [eapply triple_keeps with (P:=fun t=>t=d);
      [reflexivity|eapply valInto_correct; [exact E|exact (direct_head_pre P)]]|].
    intros ds [V K].
    assert (Fm:FullFrame (returnWork c) (directMemory c d budget) d ds).
    { eapply full_weaken; [| |exact (result_frame V)].
      - apply value_regs_work; [exists i; reflexivity|intros q Q; apply (direct_subset P); eapply without_member,Q].
      - apply value_memory_work; pose proof (direct_temps P); cbn [tempsEs] in H; lia. }
    split; [exact Fm|].
    replace (directMemory c d budget) with (directMemory c ds budget) by (unfold directMemory; rewrite (work_stack Fm); reflexivity).
    eapply IH; [exact Es|eapply direct_tail_pre; [exact P|exact V|exact K]|exact Analysis].
  - inversion Error; subst ee; apply full_exits_suffix; eapply full_exits_weaken;
      [| |eapply valInto_error_frame; [exact E|exact (direct_head_pre P)|exact Analysis]].
    + apply value_regs_work; [exists i; reflexivity|intros q Q; apply (direct_subset P); eapply without_member,Q].
    + apply value_memory_work; pose proof (direct_temps P); cbn [tempsEs] in H; lia.
Qed.
Theorem directReturnCode_error_frame c w l d first es err budget : retOk (allocation c) (first::es) (resultCount c)=true ->
  AguaL.evalArgs (first::es) l=AguaL.Error err -> DirectPre c w l d first es (pool c) 1 budget -> Analysis (genContext c) l ->
  FullExits (directReturnCode c first es (resultCount c)) "ca_error"%string (returnWork c) (directMemory c d budget) d.
Proof.
  intros Selected Error P Analysis; unfold directReturnCode; destruct (AguaL.evalArgs es l) as [vs|tailErr] eqn:Tail.
  - cbn [AguaL.evalArgs] in Error; destruct (AguaL.evalE first l) as [v|headErr] eqn:Head; cbn [AguaL.bind] in Error.
    + rewrite Tail in Error; discriminate.
    + eapply full_exits_prefix; [eapply retRegs_correct; [exact Tail|exact P]|].
      intros ds Rest.
      assert (Fm:FullFrame (returnWork c) (directMemory c d budget) d ds).
      { eapply full_weaken with (A:=directRegisters 1 es (pool c)) (B:=directMemory c d (tempsEs es)); [apply direct_regs_work; auto| |exact (direct_frame Rest)].
        unfold directMemory; apply temp_mono; [lia|pose proof (direct_temps P); cbn [tempsEs] in H; lia]. }
      split; [exact Fm|]; apply full_exits_suffix.
      eapply full_exits_weaken; [| |eapply valRax_error_frame; [exact Head|exact (direct_final_rax_pre (direct_finished Rest))|exact Analysis]].
      * apply value_regs_work; [exists 0%nat; reflexivity|intros q Q; eapply retFree_subset; eapply without_member,Q].
      * unfold directMemory; rewrite <-(work_stack Fm); apply value_memory_work; pose proof (direct_temps P); cbn [tempsEs] in H; lia.
  - apply full_exits_suffix; eapply retRegs_error_frame; [exact Tail|exact P|exact Analysis].
Qed.
Print Assumptions retRegs_error_frame.
Print Assumptions directReturnCode_error_frame.
End AguaLDirectReturnErrorFrames.
