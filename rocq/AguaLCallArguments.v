(** Exact Call argument dispatch: up to six values go in the ABI registers;
    longer lists are evaluated into stack slots and RSI receives their real
    address. This is a checked prefix of Call, before fuel/callee execution. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64Frames X64RegFrame X64FullFrame X64ExitHoare
  AguaL AguaLCompilerLeaf AguaLTemps AguaLCompileExpr AguaLGenObserve AguaLGenContract AguaLGenPrimitive AguaLGenErrorContract
  AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLArgsContract AguaLArgsCorrect AguaLArgsErrors
  AguaLRegisterArgsFacts AguaLRegisterArgsContract AguaLRegisterArgsCorrect AguaLRegisterArgsErrors.
Import ListNotations X64Words X64 X64Parse X64Hoare X64Frames X64RegFrame X64FullFrame X64ExitHoare
  AguaLCompilerLeaf AguaLTemps AguaLCompileExpr AguaLGenObserve AguaLGenContract AguaLGenPrimitive AguaLGenErrorContract
  AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLArgsContract AguaLArgsCorrect AguaLArgsErrors
  AguaLRegisterArgsFacts AguaLRegisterArgsContract AguaLRegisterArgsCorrect AguaLRegisterArgsErrors.
Set Implicit Arguments.
Module AguaLCallArguments.
Definition registerArguments (args : list AguaL.expr) := (List.length args<=?List.length argRegs)%nat.
Definition prepareCall c args := if registerArguments args then compileRegArgs c (pool c) argRegs args
  else compileArgs c 0 args++[Instruction (Lea RSI (tmp (exprContext c) 0))].
Definition CallArgsPre c w l d args budget := if registerArguments args then RegArgsPre c w l d (pool c) argRegs args budget
  else ArgsPre (exprContext c) w l d 0 args budget.
Definition callArgsRegs c := argumentRegs argRegs (pool c).
Definition callArgsMem c d args := tempRegion (regs d RSP) (localsCount c) 0 (tempsArgs 0 args).
Definition CallValues c args d vs := if registerArguments args then
  forall j v,nth_error vs j=Some v -> exists r,nth_error argRegs j=Some r /\ regs d r=v
  else SavedArgs (exprContext c) d 0 vs /\ regs d RSI=addr d (tmp (exprContext c) 0).
Record CallArgsResult c d args vs t : Prop := {
  call_arguments_frame : FullFrame (callArgsRegs c) (callArgsMem c d args) d t;
  call_arguments_values : CallValues c args t vs
}.
Lemma compile_call_factor c path xs f args : compileS c path (AguaL.Call xs f args)=
  prepareCall c args++burnFuel++[Instruction (Call (functionLabel f))]++
  storeRes (tab c) (firstn (functionResults c f) xs) 0++zeroVars (skipn (functionResults c f) xs).
Proof. reflexivity. Qed.
Lemma tempsEs_args es : forall i,(tempsEs es<=tempsArgs i es)%nat.
Proof. induction es as [|e es IH]; intro i; cbn [tempsEs tempsArgs]; [lia|specialize (IH (i+1)%nat); lia]. Qed.
Lemma tmp_regFrame ctx d t A i : RegFrame A d t -> ~A RSP -> addr t (tmp ctx i)=addr d (tmp ctx i).
Proof. intros F SP; unfold tmp; eapply addr_regFrame; [exact F|split; [exact SP|exact I]]. Qed.
Lemma savedArgs_regFrame ctx d t A i vs : RegFrame A d t -> ~A RSP -> SavedArgs ctx d i vs -> SavedArgs ctx t i vs.
Proof. intros F SP Saved j v V; rewrite (rf_memory F),(tmp_regFrame ctx _ F SP); apply Saved,V. Qed.
Theorem prepareCall_correct c w l d args vs budget : AguaL.evalArgs args l=AguaL.Ok vs -> CallArgsPre c w l d args budget ->
  Triple (prepareCall c args) (fun t=>t=d) (fun t=>CallArgsResult c d args vs t).
Proof.
  intros Eval P; unfold prepareCall,CallArgsPre in *; destruct (registerArguments args) eqn:Mode.
  - eapply triple_weaken; [intros t Eq; exact Eq| |eapply compileRegArgs_correct; [exact Eval|exact P]].
    intros t Result; constructor; [|unfold CallValues; rewrite Mode; exact (rargs_values Result)].
    eapply full_weaken; [intros r R; exact R| |exact (rargs_frame Result)].
    unfold regArgsMem,callArgsMem; apply temp_mono; [lia|apply tempsEs_args].
  - eapply triple_bind; [eapply compileArgs_correct; [exact Eval|exact P]|].
    intros ds Result; eapply triple_weaken; [intros t Eq; exact Eq| |apply lea_reg_correct].
    intros t Lea; constructor.
    + eapply full_trans_same.
      * apply full_from_memory; [intros r R; right; right; exact R|].
        eapply frame_weaken; [|exact (args_frame Result)].
        unfold argsRegion,callArgsMem; cbn [localCount exprContext]; rewrite Nat.sub_0_r; auto.
      * apply full_from_register; eapply rf_weaken; [|exact (rv_frame Lea)].
        intros r R; unfold oneReg in R; subst r; left; cbn [argRegs In]; tauto.
    + unfold CallValues; rewrite Mode; split.
      * eapply savedArgs_regFrame; [exact (rv_frame Lea)|unfold oneReg; discriminate|exact (args_values Result)].
      * rewrite (tmp_regFrame (exprContext c) _ (rv_frame Lea) ltac:(unfold oneReg; discriminate)); exact (rv_value Lea).
Qed.
Theorem prepareCall_error c w l d args err budget : AguaL.evalArgs args l=AguaL.Error err -> CallArgsPre c w l d args budget ->
  Analysis (genContext c) l -> Exits (prepareCall c args) "ca_error"%string (fun t=>t=d).
Proof.
  intros Error P Analysis; unfold prepareCall,CallArgsPre in *; destruct (registerArguments args).
  - eapply compileRegArgs_error; [exact Error|exact P|exact Analysis].
  - apply exits_suffix; eapply compileArgs_error; [exact Error|exact P].
Qed.
Print Assumptions prepareCall_correct.
Print Assumptions prepareCall_error.
End AguaLCallArguments.
