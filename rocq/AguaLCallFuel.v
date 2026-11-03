(** Call argument preparation followed by the actual fuel instructions.
    Argument values survive fuel accounting; zero fuel reaches ca_exhausted
    only after the argument prefix has successfully evaluated. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame X64ExitHoare
  AguaL AguaLCompilerFuel AguaLGenContract AguaLCompileContext AguaLCompileValues AguaLCommandRegisters
  AguaLArgsContract AguaLRegisterArgsFacts AguaLCallArguments AguaLFuelCommand.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame X64ExitHoare
  AguaLCompilerFuel AguaLGenContract AguaLCompileContext AguaLCompileValues AguaLCommandRegisters
  AguaLArgsContract AguaLRegisterArgsFacts AguaLCallArguments AguaLFuelCommand.
Set Implicit Arguments.
Module AguaLCallFuel.
Definition callPrefix c args := prepareCall c args++AguaLCompileValues.burnFuel.
Definition callPrefixRegs c := regUnion (callArgsRegs c) (oneReg R14).
Record CallPrefixResult c d args vs t : Prop := {
  call_prefix_frame : FullFrame (callPrefixRegs c) (callArgsMem c d args) d t;
  call_prefix_values : CallValues c args t vs;
  call_prefix_fuel : U (regs t R14)=(U (regs d R14)-1)%Z
}.
Lemma argument_register_not_fuel r : In r argRegs -> r<>R14.
Proof. cbn [argRegs In]; intuition congruence. Qed.
Lemma call_args_fuel_free c : ~callArgsRegs c R14.
Proof.
  intros [Arg|[Pool|Scratch]].
  - exact (argument_register_not_fuel Arg eq_refl).
  - destruct (@pool_no_reserved c R14 Pool) as [_ [_ [Not _]]]; apply Not; reflexivity.
  - unfold scratch in Scratch; intuition discriminate.
Qed.
Lemma callValues_burned c args d vs : CallValues c args d vs -> CallValues c args (burned d) vs.
Proof.
  unfold CallValues; destruct (registerArguments args); intro Values.
  - intros j v J; destruct (Values j v J) as [r [R Value]]; exists r; split; [exact R|].
    rewrite burned_frame; [exact Value|apply argument_register_not_fuel; eapply nth_error_In,R].
  - destruct Values as [Saved Pointer]; split.
    + eapply savedArgs_regFrame; [apply burned_regFrame|unfold oneReg; discriminate|exact Saved].
    + rewrite (tmp_regFrame (exprContext c) _ (burned_regFrame d) ltac:(unfold oneReg; discriminate)),burned_frame by discriminate.
      exact Pointer.
Qed.
Theorem callPrefix_correct c w l d args vs budget : AguaL.evalArgs args l=AguaL.Ok vs ->
  CallArgsPre c w l d args budget -> (0<U (regs d R14))%Z ->
  Triple (callPrefix c args) (fun t=>t=d) (fun t=>CallPrefixResult c d args vs t).
Proof.
  intros Eval P Fuel; unfold callPrefix; eapply triple_bind; [eapply prepareCall_correct; [exact Eval|exact P]|].
  intros ds Args; assert (SameFuel : regs ds R14=regs d R14) by (apply (full_regs (call_arguments_frame Args)),call_args_fuel_free).
  eapply triple_weaken with (Q:=fun t=>t=burned ds); [intros t Eq; exact Eq| |apply burnFuel_positive; rewrite SameFuel; exact Fuel].
  intros t Eq; subst t; constructor.
  - eapply full_trans_same.
    + eapply full_weaken; [intros r R; left; exact R|intros q Q; exact Q|exact (call_arguments_frame Args)].
    + apply full_from_register; eapply rf_weaken; [intros r R; right; exact R|apply burned_regFrame].
  - apply callValues_burned,(call_arguments_values Args).
  - rewrite burned_positive_value,SameFuel; [reflexivity|rewrite SameFuel; exact Fuel].
Qed.
Theorem callPrefix_exhausted c w l d args vs budget : AguaL.evalArgs args l=AguaL.Ok vs ->
  CallArgsPre c w l d args budget -> U (regs d R14)=0%Z ->
  Exits (callPrefix c args) "ca_exhausted"%string (fun t=>t=d).
Proof.
  intros Eval P Fuel; unfold callPrefix; eapply exits_prefix; [eapply prepareCall_correct; [exact Eval|exact P]|].
  intros ds Args; apply burnFuel_zero; rewrite (full_regs (call_arguments_frame Args) R14 (@call_args_fuel_free c)); exact Fuel.
Qed.
Print Assumptions callPrefix_correct.
Print Assumptions callPrefix_exhausted.
End AguaLCallFuel.
