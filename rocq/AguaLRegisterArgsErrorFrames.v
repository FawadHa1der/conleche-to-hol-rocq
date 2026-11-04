(** Register-argument errors retain the exact selected argument registers
    and tempsEs footprint, including writes by earlier successful arguments. *)
From Stdlib Require Import Lists.List Strings.String micromega.Lia.
From ConLeche Require Import X64 X64Hoare X64FullFrame X64FullExit X64Ownership AguaL AguaLTemps AguaLCompileContext AguaLCompileValues
  AguaLGenErrorContract AguaLValueRefinement AguaLValueErrorFrames AguaLRegisterArgsFacts AguaLRegisterArgsContract.
Import ListNotations X64 X64Hoare X64FullFrame X64FullExit X64Ownership AguaLTemps AguaLCompileContext AguaLCompileValues
  AguaLGenErrorContract AguaLValueRefinement AguaLValueErrorFrames AguaLRegisterArgsFacts AguaLRegisterArgsContract.
Set Implicit Arguments.
Module AguaLRegisterArgsErrorFrames.
Theorem register_args_error_frame c w l es : forall fr rs budget d err,
  AguaL.evalArgs es l=AguaL.Error err -> RegArgsPre c w l d fr rs es budget -> Analysis (genContext c) l ->
  FullExits (compileRegArgs c fr rs es) "ca_error"%string (argumentRegs rs fr) (regArgsMem c d es) d.
Proof.
  induction es as [|e es IH]; intros fr rs budget d err Error Pre Analysis; cbn [AguaL.evalArgs] in Error; [discriminate|].
  destruct rs as [|r rs]; [pose proof (rargs_length Pre); cbn [List.length] in H; lia|].
  destruct (AguaL.evalE e l) as [v|ee] eqn:E; cbn [AguaL.bind] in Error; cbn [compileRegArgs].
  - destruct (AguaL.evalArgs es l) as [vs|ee] eqn:Es; [discriminate|]. inversion Error; subst ee.
    eapply full_exits_prefix; [eapply triple_keeps with (P:=fun t=>t=d);
      [reflexivity|eapply valInto_correct; [exact E|exact (rargs_head_pre Pre)]]|].
    intros ds [V Keep]; pose proof (@rargs_value_frame c w l d ds fr r rs e es budget v Pre V) as Frame.
    split; [exact Frame|].
    pose proof (IH (without r fr) rs budget ds err eq_refl (rargs_tail_pre Pre V Keep) Analysis) as Tail.
    eapply full_exits_weaken; [apply argument_regs_tail| |exact Tail].
    unfold regArgsMem; rewrite (full_regs Frame RSP (rargs_stack_free Pre)); apply temp_mono; cbn [tempsEs]; lia.
  - inversion Error; subst ee; apply full_exits_suffix.
    eapply full_exits_weaken; [apply argument_regs_head|apply rargs_head_mem|].
    eapply valInto_error_frame; [exact E|exact (rargs_head_pre Pre)|exact Analysis].
Qed.
Print Assumptions register_args_error_frame.
End AguaLRegisterArgsErrorFrames.
