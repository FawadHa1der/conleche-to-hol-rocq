(** Complete genInPlace expression-error propagation. Constant shifts cannot
    fail; generated operands use the proved actual ca_error exit before any
    destination write. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64 X64Hoare X64RegisterExit X64CompilerBin AguaL AguaLCompileExpr AguaLExprFacts AguaLGenObserve
  AguaLGenFramedErrorContract AguaLGenStoreValue AguaLCompileContext AguaLCompileStores
  AguaLInPlaceAlu AguaLInPlaceAluFrames AguaLInPlaceSelectors AguaLInPlaceCorrect.
Import ListNotations X64 X64Hoare X64RegisterExit X64CompilerBin AguaLCompileExpr AguaLExprFacts AguaLGenObserve
  AguaLGenFramedErrorContract AguaLGenStoreValue AguaLCompileContext AguaLCompileStores
  AguaLInPlaceAlu AguaLInPlaceAluFrames AguaLInPlaceSelectors AguaLInPlaceCorrect.
Set Implicit Arguments.
Module AguaLInPlaceErrorFrames.
Theorem genInPlace_error_frame c w l x e d err code : genInPlace c x e=Some code ->
  AguaL.evalE e l=AguaL.Error err -> PoolPre c w l d e (pool c) -> Layouts (exprContext c) e ->
  Analysis (genContext c) l -> RegExits code "ca_error"%string (fun r=>In r (pool c)) d.
Proof.
  intros Code Eval P Layout Analysis; destruct (@genInPlace_shape c x e code Code) as [op [b Shape]]; subst e.
  destruct (pool_source P) as [FX FB]; destruct (pool_registers P) as [SX SB]; destruct Layout as [_ LB].
  cbn [AguaL.evalE AguaL.bind] in Eval; destruct (AguaL.evalE b l) as [right|eb] eqn:EB; [discriminate|].
  inversion Eval; subst err.
  assert (PB : PoolPre c w l d b (pool c)) by (eapply pool_pre_child; [exact P|exact FB|exact SB]).
  assert (Generic : op<>BShl -> op<>BShr -> op<>BMulHi -> RegExits code "ca_error"%string (fun r=>In r (pool c)) d).
  { intros Shl Shr Hi; rewrite (@genInPlace_plain_factor c x op b Shl Shr Hi) in Code.
    eapply genLocalAlu_error_frame; [exact Code|exact EB|exact PB|exact LB|exact Analysis]. }
  assert (Memory : lookupAlloc x (allocation c)=None -> RegExits code "ca_error"%string (fun r=>In r (pool c)) d).
  { intro Alloc; rewrite (@genInPlace_memory_factor c x op b Alloc) in Code.
    eapply genLocalAlu_error_frame; [exact Code|exact EB|exact PB|exact LB|exact Analysis]. }
  destruct op; try (apply Generic; discriminate).
  all: destruct (lookupAlloc x (allocation c)) as [r|] eqn:Alloc; [|apply Memory; reflexivity];
    unfold genInPlace in Code; rewrite Nat.eqb_refl in Code; cbn [negb] in Code; rewrite Alloc in Code;
    destruct b; try discriminate; discriminate EB.
Qed.
Print Assumptions genInPlace_error_frame.
End AguaLInPlaceErrorFrames.
