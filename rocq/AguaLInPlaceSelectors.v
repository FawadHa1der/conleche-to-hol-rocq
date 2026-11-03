(** Equality between the actual genInPlace selector and the arithmetic
    operand helper, with its constant-shift fast paths kept explicit. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words X64 X64Parse X64CompilerBin AguaL AguaLOperands AguaLCompileExpr
  AguaLGen AguaLGenPrimitive AguaLCompileContext AguaLCompileStores AguaLLocalTarget AguaLLocalArithmetic AguaLInPlaceAlu.
Import ListNotations X64Words X64 X64Parse X64CompilerBin AguaLOperands AguaLCompileExpr
  AguaLGen AguaLGenPrimitive AguaLCompileContext AguaLCompileStores AguaLLocalTarget AguaLLocalArithmetic AguaLInPlaceAlu.
Set Implicit Arguments.
Module AguaLInPlaceSelectors.
Lemma genInPlace_plain_factor c x op e : op<>BShl -> op<>BShr -> op<>BMulHi ->
  genInPlace c x (AguaL.Binary op (AguaL.Var x) e)=genLocalAlu c x op e.
Proof.
  intros Shl Shr Hi; unfold genInPlace; rewrite Nat.eqb_refl; cbn [negb].
  unfold genLocalAlu,localOpnd,localAlu,localSlot.
  destruct (lookupAlloc x (allocation c)) as [r|]; destruct op; try contradiction;
    destruct (simpleOp (leafContext (exprContext c)) e) as [[[s|a]|z]|]; reflexivity.
Qed.
Lemma genInPlace_memory_factor c x op e : lookupAlloc x (allocation c)=None ->
  genInPlace c x (AguaL.Binary op (AguaL.Var x) e)=genLocalAlu c x op e.
Proof.
  intro Alloc; unfold genInPlace; rewrite Nat.eqb_refl; cbn [negb]; rewrite Alloc.
  unfold genLocalAlu,localOpnd,localAlu,localSlot; rewrite Alloc.
  destruct (simpleOp (leafContext (exprContext c)) e) as [[[s|a]|z]|]; reflexivity.
Qed.
Lemma genInPlace_shape c x e code : genInPlace c x e=Some code ->
  exists op b,e=AguaL.Binary op (AguaL.Var x) b.
Proof.
  destruct e; cbn [genInPlace]; intro Code; try discriminate.
  destruct e1; try discriminate; destruct (negb (Nat.eqb n x)) eqn:Eq; [discriminate|].
  apply negb_false_iff,Nat.eqb_eq in Eq; subst n; eauto.
Qed.
Print Assumptions genInPlace_plain_factor.
End AguaLInPlaceSelectors.
