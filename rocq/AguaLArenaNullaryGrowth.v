(** A missing nullary key appends the first node and cannot trigger source growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNullaryGrowth.
Lemma three_unsigned : U (W 3)=3. Proof. reflexivity. Qed.
Lemma four_unsigned : U (W 4)=4. Proof. reflexivity. Qed.
Local Opaque U W add mul.
Theorem nullary_no_growth s m t c : TierLayout s m t -> c=W 0 ->
  (U (mul (slotCount (slotArray s) m t) (W 3)) <? U (mul (add c (W 1)) (W 4)))=false.
Proof.
  intros [Size [Minimum [Multiple [Room Offset]]]] ->.
  assert (Add:add (W 0) (W 1)=W 1) by reflexivity; rewrite Add.
  rewrite !mul_unsigned,one_unsigned,three_unsigned,four_unsigned,Z.mul_1_l.
  rewrite (Z.mod_small 4 wordModulus) by (unfold wordModulus; lia).
  rewrite Z.mod_small; [apply Z.ltb_ge; lia|].
  pose proof (U_range (slotOffset (slotArray s) m t)); unfold wordModulus; lia.
Qed.
Print Assumptions nullary_no_growth.
End AguaLArenaNullaryGrowth.
