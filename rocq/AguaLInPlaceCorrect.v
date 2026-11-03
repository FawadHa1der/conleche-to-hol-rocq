(** Complete successful genInPlace selector refinement: all direct/generated
    right operands, register and stack locals, and both constant shifts. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64CompilerBin AguaL AguaLOperands AguaLLeafObservation AguaLCompileExpr
  AguaLExprFacts AguaLGenObserve AguaLGenContract AguaLGenStoreValue AguaLGenStore AguaLGenPrimitive
  AguaLCompileContext AguaLCompileStores AguaLLocalTarget AguaLLocalArithmetic AguaLLocalUpdate AguaLLocalShift AguaLInPlaceAlu AguaLInPlaceSelectors.
Import ListNotations X64Words X64 X64Parse X64Hoare X64CompilerBin AguaLOperands AguaLLeafObservation AguaLCompileExpr
  AguaLExprFacts AguaLGenObserve AguaLGenContract AguaLGenStoreValue AguaLGenStore AguaLGenPrimitive
  AguaLCompileContext AguaLCompileStores AguaLLocalTarget AguaLLocalArithmetic AguaLLocalUpdate AguaLLocalShift AguaLInPlaceAlu AguaLInPlaceSelectors.
Set Implicit Arguments.
Module AguaLInPlaceCorrect.
Lemma pool_pre_child c w l d root child fr : PoolPre c w l d root fr ->
  Facts (exprContext c) w l d child -> RegSafe (exprContext c) child (fun r=>In r fr) -> PoolPre c w l d child fr.
Proof. intros P Facts Safe; constructor; try (apply P); assumption. Qed.
Lemma local_free c x A : RegSafe (exprContext c) (AguaL.Var x) A -> OperandFree A (RM (localRM c x)).
Proof. intro Safe; apply Safe; reflexivity. Qed.
Theorem genInPlace_correct c w l x e d value code :
  genInPlace c x e=Some code -> AguaL.evalE e l=AguaL.Ok value -> PoolPre c w l d e (pool c) -> Layouts (exprContext c) e ->
  Triple code (fun t=>t=d) (fun t=>LocalUpdateResult (fun r=>In r (pool c)) (fun _=>False) c x d value t).
Proof.
  intros Code Eval P Layout; destruct (@genInPlace_shape c x e code Code) as [op [b Shape]]; subst e.
  destruct (pool_source P) as [FX FB]; destruct (pool_registers P) as [SX SB]; destruct Layout as [_ LB].
  cbn [AguaL.evalE AguaL.bind] in Eval; destruct (AguaL.evalE b l) as [right|err] eqn:EB; [|discriminate].
  inversion Eval; subst value.
  assert (PB : PoolPre c w l d b (pool c)) by (eapply pool_pre_child; [exact P|exact FB|exact SB]).
  pose proof (@facts_local_value c w l d x FX) as Old; pose proof (@local_free c x (fun r=>In r (pool c)) SX) as Free.
  assert (Generic : op<>BShl -> op<>BShr -> op<>BMulHi ->
    Triple code (fun t=>t=d) (fun t=>LocalUpdateResult (fun r=>In r (pool c)) (fun _=>False) c x d (evalBin op (AguaL.locals l x) right) t)).
  { intros Shl Shr Hi; rewrite (@genInPlace_plain_factor c x op b Shl Shr Hi) in Code.
    eapply genLocalAlu_correct; [exact Code|exact EB|exact PB|exact LB|exact Old|exact Free]. }
  assert (Memory : lookupAlloc x (allocation c)=None ->
    Triple code (fun t=>t=d) (fun t=>LocalUpdateResult (fun r=>In r (pool c)) (fun _=>False) c x d (evalBin op (AguaL.locals l x) right) t)).
  { intro Alloc; rewrite (@genInPlace_memory_factor c x op b Alloc) in Code.
    eapply genLocalAlu_correct; [exact Code|exact EB|exact PB|exact LB|exact Old|exact Free]. }
  destruct op; try (apply Generic; discriminate).
  - destruct (lookupAlloc x (allocation c)) as [r|] eqn:Alloc; [|apply Memory; reflexivity].
    unfold genInPlace in Code; rewrite Nat.eqb_refl in Code; cbn [negb] in Code; rewrite Alloc in Code.
    destruct b; try discriminate; cbn [AguaL.evalE] in EB; inversion EB; subst right.
    inversion Code; subst code; eapply triple_weaken; [intros t Eq; exact Eq| |eapply localShift_correct with (left:=true); [exact Alloc|exact Old]].
    intros t Store; apply local_store_update,Store.
  - destruct (lookupAlloc x (allocation c)) as [r|] eqn:Alloc; [|apply Memory; reflexivity].
    unfold genInPlace in Code; rewrite Nat.eqb_refl in Code; cbn [negb] in Code; rewrite Alloc in Code.
    destruct b; try discriminate; cbn [AguaL.evalE] in EB; inversion EB; subst right.
    inversion Code; subst code; eapply triple_weaken; [intros t Eq; exact Eq| |eapply localShift_correct with (left:=false); [exact Alloc|exact Old]].
    intros t Store; apply local_store_update,Store.
  - destruct (lookupAlloc x (allocation c)) as [r|] eqn:Alloc; [|apply Memory; reflexivity].
    unfold genInPlace in Code; rewrite Nat.eqb_refl in Code; cbn [negb] in Code; rewrite Alloc in Code; destruct b; discriminate.
Qed.
Print Assumptions genInPlace_correct.
End AguaLInPlaceCorrect.
