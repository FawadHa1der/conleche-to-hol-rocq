(** Direct or generated right operands for actual in-place local arithmetic.
    Memory locals prohibit a second memory operand exactly as upstream does. *)
From Stdlib Require Import Lists.List Bool.Bool Strings.String.
From ConLeche Require Import X64 X64Parse X64Hoare X64RegFrame X64ExitHoare X64CompilerBin
  AguaL AguaLOperands AguaLLeafObservation AguaLCompileExpr AguaLExprFacts AguaLExprBinary AguaLScalar
  AguaLGen AguaLGenObserve AguaLGenContract AguaLGenCorrect AguaLGenErrorContract AguaLGenErrors AguaLErrorFacts AguaLGenStoreValue
  AguaLCompileContext AguaLCompileStores AguaLCommandRegisters AguaLLocalTarget AguaLLocalArithmetic AguaLLocalUpdate.
Import ListNotations X64 X64Parse X64Hoare X64RegFrame X64ExitHoare X64CompilerBin
  AguaLOperands AguaLLeafObservation AguaLCompileExpr AguaLExprFacts AguaLExprBinary AguaLScalar
  AguaLGen AguaLGenObserve AguaLGenContract AguaLGenCorrect AguaLGenErrorContract AguaLGenErrors AguaLErrorFacts AguaLGenStoreValue
  AguaLCompileContext AguaLCompileStores AguaLCommandRegisters AguaLLocalTarget AguaLLocalArithmetic AguaLLocalUpdate.
Set Implicit Arguments.
Module AguaLInPlaceAlu.
Definition localOpnd c x e := match lookupAlloc x (allocation c) with
  | Some _=>simpleOp (leafContext (exprContext c)) e
  | None=>match simpleOp (leafContext (exprContext c)) e with
    | Some (Imm k)=>Some (Imm k)|Some (RM (Reg r))=>Some (RM (Reg r))|_=>None end end.
Definition genLocalAlu c x op e := match localOpnd c x e with
  | Some o=>option_map (fun instr=>[Instruction instr]) (localAlu c x op o)
  | None=>match pool c with r::fr=>obind (gen (genContext c) e r fr)
      (fun code=>option_map (fun instr=>code++[Instruction instr]) (localAlu c x op (RM (Reg r))))
    | []=>None end end.
Lemma localOpnd_simple c x e o : localOpnd c x e=Some o -> simpleOp (leafContext (exprContext c)) e=Some o.
Proof.
  unfold localOpnd; destruct (lookupAlloc x (allocation c)); [auto|].
  destruct (simpleOp (leafContext (exprContext c)) e) as [[[r|a]|z]|]; intro H; try discriminate; inversion H; reflexivity.
Qed.
Lemma pool_stack_free c : ~In RSP (pool c).
Proof. intro InPool; pose proof (@pool_no_reserved c RSP InPool) as [Neq _]; apply Neq; reflexivity. Qed.
Theorem genLocalAlu_correct c w l x op e d left right code :
  genLocalAlu c x op e=Some code -> AguaL.evalE e l=AguaL.Ok right -> PoolPre c w l d e (pool c) -> Layouts (exprContext c) e ->
  localValue c x d left -> OperandFree (fun r=>In r (pool c)) (RM (localRM c x)) ->
  Triple code (fun t=>t=d) (fun t=>LocalUpdateResult (fun r=>In r (pool c)) (fun _=>False) c x d (evalBin op left right) t).
Proof.
  intros Code Eval P Layout Old Free; pose proof (@pool_stack_free c) as Stack.
  unfold genLocalAlu in Code; destruct (localOpnd c x e) as [o|] eqn:Op.
  - destruct (localAlu c x op o) as [instr|] eqn:Alu; [|discriminate]; inversion Code; subst code.
    pose proof (@localOpnd_simple c x e o Op) as Simple.
    eapply triple_weaken; [intros t Eq; exact Eq| |eapply localAlu_correct;
      [exact Alu|exact Old|eapply simpleOp_ready; [eapply facts_simple;
        [exact (pool_source P)|eapply simpleOp_simple; exact Simple|exact Eval]|exact Simple]]].
    intros t Store; apply local_store_update,Store.
  - destruct (pool c) as [|r fr] eqn:Pool; [discriminate|].
    destruct (gen (genContext c) e r fr) as [body|] eqn:Gen; [|discriminate].
    destruct (localAlu c x op (RM (Reg r))) as [instr|] eqn:Alu; [|discriminate].
    inversion Code; subst code; eapply triple_bind;
      [exact (@gen_correct (genContext c) w l e Layout r fr d right body Gen Eval (pool_pre_cons P))|].
    intros mid V; eapply triple_weaken;
      [intros t Eq; exact Eq| |eapply localAlu_correct;
        [exact Alu|eapply localValue_regFrame; [exact (rv_frame V)|exact Free|exact Old]|
         cbn [operandValue]; rewrite (rv_value V); reflexivity]].
    intros t Store; eapply local_after_regFrame; [exact (rv_frame V)|exact Stack|exact Store].
Qed.
Theorem genLocalAlu_error c w l x op e d err code :
  genLocalAlu c x op e=Some code -> AguaL.evalE e l=AguaL.Error err -> PoolPre c w l d e (pool c) ->
  Layouts (exprContext c) e -> Analysis (genContext c) l -> Exits code "ca_error"%string (fun t=>t=d).
Proof.
  intros Code Eval P Layout Analysis; unfold genLocalAlu in Code; destruct (localOpnd c x e) as [o|] eqn:Op.
  - exfalso; eapply simple_no_error; [eapply simpleOp_simple; eapply localOpnd_simple; exact Op|exact Eval].
  - destruct (pool c) as [|r fr]; [discriminate|].
    destruct (gen (genContext c) e r fr) as [body|] eqn:Gen; [|discriminate].
    destruct (localAlu c x op (RM (Reg r))) as [instr|]; [|discriminate].
    inversion Code; subst code; apply exits_suffix.
    exact (@gen_error_correct (genContext c) w l e r fr d body err Gen Eval (pool_pre_cons P) Layout Analysis).
Qed.
Print Assumptions genLocalAlu_correct.
Print Assumptions genLocalAlu_error.
End AguaLInPlaceAlu.
