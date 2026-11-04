(** Optimized store-value errors retain the actual register-pool frame. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame X64RegisterExit AguaL AguaLOperands AguaLLeafObservation
  AguaLTemps AguaLScalar AguaLCompileExpr AguaLHeapView AguaLTier AguaLExprFacts AguaLExprBinary
  AguaLGen AguaLGenObserve AguaLGenContract AguaLGenCorrect AguaLGenFramedErrorContract AguaLGenErrorFrames AguaLErrorFacts
  AguaLCompileContext AguaLCompileStores.
Import ListNotations X64Words X64 X64Hoare X64RegFrame X64RegisterExit AguaLOperands AguaLLeafObservation
  AguaLTemps AguaLScalar AguaLCompileExpr AguaLHeapView AguaLTier AguaLExprFacts AguaLExprBinary
  AguaLGen AguaLGenObserve AguaLGenContract AguaLGenCorrect AguaLGenFramedErrorContract AguaLGenErrorFrames AguaLErrorFacts
  AguaLCompileContext AguaLCompileStores.
Set Implicit Arguments.
From ConLeche Require Import AguaLGenStoreValue.
Import AguaLGenStoreValue.
Module AguaLGenStoreValueFrames.
Theorem genStV_error_frame c w l e fr code src rest d err : genStV c e fr=Some (code,src,rest) ->
  AguaL.evalE e l=AguaL.Error err -> PoolPre c w l d e fr -> Layouts (exprContext c) e -> Analysis (genContext c) l ->
  RegExits code "ca_error"%string (fun r=>In r fr) d.
Proof.
  intros Code Eval P Layout Analysis; unfold genStV in Code.
  destruct (simpleOp (leafContext (exprContext c)) e) as [o|] eqn:Op.
  - exfalso; eapply simple_no_error; [eapply simpleOp_simple,Op|exact Eval].
  - destruct fr as [|r rs]; [discriminate|]; destruct (gen (genContext c) e r rs) as [body|] eqn:Gen; [|discriminate].
    inversion Code; subst code src rest; exact (@gen_error_correct (genContext c) w l e r rs d body err Gen Eval (pool_pre_cons P) Layout Analysis).
Qed.
Print Assumptions genStV_error_frame.
End AguaLGenStoreValueFrames.
