(** In-place operand errors occur before updating the selected local. *)
From Stdlib Require Import Lists.List Bool.Bool Strings.String.
From ConLeche Require Import X64 X64Parse X64Hoare X64RegFrame X64RegisterExit X64CompilerBin
  AguaL AguaLOperands AguaLLeafObservation AguaLCompileExpr AguaLExprFacts AguaLExprBinary AguaLScalar
  AguaLGen AguaLGenObserve AguaLGenContract AguaLGenCorrect AguaLGenFramedErrorContract AguaLGenErrorFrames AguaLErrorFacts AguaLGenStoreValue
  AguaLCompileContext AguaLCompileStores AguaLCommandRegisters AguaLLocalTarget AguaLLocalArithmetic AguaLLocalUpdate.
Import ListNotations X64 X64Parse X64Hoare X64RegFrame X64RegisterExit X64CompilerBin
  AguaLOperands AguaLLeafObservation AguaLCompileExpr AguaLExprFacts AguaLExprBinary AguaLScalar
  AguaLGen AguaLGenObserve AguaLGenContract AguaLGenCorrect AguaLGenFramedErrorContract AguaLGenErrorFrames AguaLErrorFacts AguaLGenStoreValue
  AguaLCompileContext AguaLCompileStores AguaLCommandRegisters AguaLLocalTarget AguaLLocalArithmetic AguaLLocalUpdate.
Set Implicit Arguments.
From ConLeche Require Import AguaLInPlaceAlu.
Import AguaLInPlaceAlu.
Module AguaLInPlaceAluFrames.
Theorem genLocalAlu_error_frame c w l x op e d err code :
  genLocalAlu c x op e=Some code -> AguaL.evalE e l=AguaL.Error err -> PoolPre c w l d e (pool c) ->
  Layouts (exprContext c) e -> Analysis (genContext c) l -> RegExits code "ca_error"%string (fun r=>In r (pool c)) d.
Proof.
  intros Code Eval P Layout Analysis; unfold genLocalAlu in Code; destruct (localOpnd c x e) as [o|] eqn:Op.
  - exfalso; eapply simple_no_error; [eapply simpleOp_simple; eapply localOpnd_simple; exact Op|exact Eval].
  - destruct (pool c) as [|r fr]; [discriminate|].
    destruct (gen (genContext c) e r fr) as [body|] eqn:Gen; [|discriminate].
    destruct (localAlu c x op (RM (Reg r))) as [instr|]; [|discriminate].
    inversion Code; subst code; apply reg_exits_suffix.
    exact (@gen_error_correct (genContext c) w l e r fr d body err Gen Eval (pool_pre_cons P) Layout Analysis).
Qed.
Print Assumptions genLocalAlu_error_frame.
End AguaLInPlaceAluFrames.
