(** Mathematical layout facts derived from the exact presize bit-vector guard. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLCapacityWords AguaLConsPresize.
Import ListNotations X64Words X64CompilerBin AguaL AguaLCapacityWords AguaLConsPresize.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPresizeWords.

Lemma presize_mask n : evalCmp Eq (evalBin BAnd n (W 7)) (W 0)=true -> U n mod 8=0.
Proof.
  unfold evalCmp,evalBin,eqb; change (U (W 7)) with 7; change (U (W 0)) with 0.
  intro Mask; apply Z.eqb_eq in Mask; rewrite U_W in Mask.
  change 7 with (Z.ones 3) in Mask; rewrite Z.land_ones in Mask by lia.
  change (2^3) with 8 in Mask.
  rewrite Z.mod_small in Mask; [exact Mask|].
  pose proof (Z.mod_pos_bound (U n) 8 ltac:(lia)); unfold wordModulus; lia.
Qed.
Lemma presize_twice n : U n<=1152921504606846976 ->
  U (evalBin BAdd (evalBin BMul n (W 2)) (W 2))=2*U n+2.
Proof.
  intro Bound; pose proof (U_range n) as Range.
  assert (Mul:U (mul n (W 2))=U n*2).
  { rewrite mul_unsigned; change (U (W 2)) with 2.
    apply Z.mod_small; unfold wordModulus in *; lia. }
  change (U (add (mul n (W 2)) (W 2))=2*U n+2).
  rewrite add_unsigned,Mul; change (U (W 2)) with 2.
  rewrite Z.mod_small by (unfold wordModulus in *; lia); lia.
Qed.
Lemma presize_eight_unsigned : U (W 8)=8.
Proof. reflexivity. Qed.
Lemma presize_limit_unsigned : U (W 1152921504606846976)=1152921504606846976.
Proof. reflexivity. Qed.
Local Opaque U W evalBin len64.
Theorem presize_gate_layout m a n :
  Z.of_nat (List.length (words m (tier0 a)))<wordModulus ->
  presizeGate m a n=true ->
  8<=U n /\ U n<=1152921504606846976 /\ U n mod 8=0 /\
  2+2*U n<=Z.of_nat (List.length (words m (tier0 a))).
Proof.
  intros Fit Gate; unfold presizeGate in Gate; rewrite !andb_true_iff in Gate.
  destruct Gate as [Mask [Low [High Room]]].
  pose proof (presize_mask n Mask) as Aligned.
  cbn [evalCmp] in Low,High,Room; apply Z.leb_le in Low; apply Z.leb_le in High; apply Z.leb_le in Room.
  rewrite presize_eight_unsigned in Low.
  rewrite presize_limit_unsigned in High.
  rewrite presize_twice in Room by exact High.
  rewrite observed_length_fit in Room by exact Fit; repeat split; lia.
Qed.
Local Transparent evalBin.
Lemma presize_count n : 8<=U n -> U n<=1152921504606846976 ->
  add (evalBin BSub n (W 8)) (W 8)=n.
Proof.
  intros Low High; apply U_injective.
  unfold evalBin.
  rewrite add_unsigned,sub_unsigned,presize_eight_unsigned.
  rewrite (Z.mod_small (U n-8) wordModulus) by (unfold wordModulus; lia).
  rewrite Z.sub_add,Z.mod_small; [reflexivity|pose proof (U_range n); exact H].
Qed.
Print Assumptions presize_gate_layout.
End AguaLPresizeWords.
