(** Exact argument-preparation footprint uses tempsEs for register mode,
    preserving the upstream optimized frame size without surplus spills. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64Frames X64RegFrame X64FullFrame X64ExitHoare
  AguaL AguaLCompilerLeaf AguaLTemps AguaLCompileExpr AguaLGenObserve AguaLGenContract AguaLGenPrimitive AguaLGenErrorContract
  AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLArgsContract AguaLArgsCorrect AguaLArgsErrors
  AguaLRegisterArgsFacts AguaLRegisterArgsContract AguaLRegisterArgsCorrect AguaLRegisterArgsErrors AguaLCallArguments AguaLActualTemps.
Import ListNotations X64Words X64 X64Parse X64Hoare X64Frames X64RegFrame X64FullFrame X64ExitHoare
  AguaLCompilerLeaf AguaLTemps AguaLCompileExpr AguaLGenObserve AguaLGenContract AguaLGenPrimitive AguaLGenErrorContract
  AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLArgsContract AguaLArgsCorrect AguaLArgsErrors
  AguaLRegisterArgsFacts AguaLRegisterArgsContract AguaLRegisterArgsCorrect AguaLRegisterArgsErrors AguaLCallArguments AguaLActualTemps.
Set Implicit Arguments.
Module AguaLTightCallArguments.
Definition callArgumentTemps args := if registerArguments args then tempsEs args else tempsArgs 0 args.
Definition tightCallMemory c d args := tempRegion (regs d RSP) (localsCount c) 0 (callArgumentTemps args).
Record TightCallArgsResult c d args vs t : Prop := {
  tight_arguments_frame : FullFrame (callArgsRegs c) (tightCallMemory c d args) d t;
  tight_arguments_values : CallValues c args t vs
}.
Lemma call_argument_temps c xs f args : tempsS (allocation c) (resultCount c) (AguaL.Call xs f args)=callArgumentTemps args.
Proof. reflexivity. Qed.
Theorem prepare_call_tight c w l d args vs budget : AguaL.evalArgs args l=AguaL.Ok vs -> CallArgsPre c w l d args budget ->
  Triple (prepareCall c args) (fun t=>t=d) (fun t=>TightCallArgsResult c d args vs t).
Proof.
  intros Eval P; unfold prepareCall,CallArgsPre in *; destruct (registerArguments args) eqn:Mode.
  - eapply triple_weaken; [intros t Eq; exact Eq| |eapply compileRegArgs_correct; [exact Eval|exact P]].
    intros t Result; constructor; [|unfold CallValues; rewrite Mode; exact (rargs_values Result)].
    eapply full_weaken; [intros r R; exact R| |exact (rargs_frame Result)].
    unfold regArgsMem,tightCallMemory,callArgumentTemps; rewrite Mode; auto.
  - eapply triple_bind; [eapply compileArgs_correct; [exact Eval|exact P]|].
    intros ds Result; eapply triple_weaken; [intros t Eq; exact Eq| |apply lea_reg_correct].
    intros t Lea; constructor.
    + eapply full_trans_same.
      * apply full_from_memory; [intros r R; right; right; exact R|].
        eapply frame_weaken; [|exact (args_frame Result)].
        unfold argsRegion,tightCallMemory,callArgumentTemps; rewrite Mode; cbn [localCount exprContext]; rewrite Nat.sub_0_r; auto.
      * apply full_from_register; eapply rf_weaken; [|exact (rv_frame Lea)].
        intros r R; unfold oneReg in R; subst r; left; cbn [argRegs In]; tauto.
    + unfold CallValues; rewrite Mode; split.
      * eapply savedArgs_regFrame; [exact (rv_frame Lea)|unfold oneReg; discriminate|exact (args_values Result)].
      * rewrite (tmp_regFrame (exprContext c) _ (rv_frame Lea) ltac:(unfold oneReg; discriminate)); exact (rv_value Lea).
Qed.
Print Assumptions prepare_call_tight.
End AguaLTightCallArguments.
