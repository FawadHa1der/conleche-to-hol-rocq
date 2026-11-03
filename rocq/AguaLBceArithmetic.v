(** Word arithmetic used by the upstream upper-bound analysis. Bounds are
    proved for wrapping 64-bit addition, bitwise and, and masked shifts. *)
From Stdlib Require Import NArith.NArith ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaLBce AguaLBceFacts.
Import X64Words X64CompilerBin AguaLBce AguaLBceFacts.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLBceArithmetic.
Lemma and_bounds a b : U (evalBin BAnd a b)<=U a /\ U (evalBin BAnd a b)<=U b.
Proof.
  pose proof (proj1 (N2Z.inj_le _ _) (N.land_le_l (unsignedN a) (unsignedN b))) as A.
  pose proof (proj1 (N2Z.inj_le _ _) (N.land_le_r (unsignedN a) (unsignedN b))) as B.
  rewrite N2Z.inj_land,!unsignedN_Z in A,B.
  assert (NN : 0<=Z.land (U a) (U b)) by (apply Z.land_nonneg; left; apply (proj1 (U_range a))).
  cbn [evalBin]; rewrite U_W,Z.mod_small by (pose proof (U_range a); lia); auto.
Qed.
Lemma shr_unsigned a s : U (evalBin BShr a s)=Z.shiftr (U a) (U s mod 64).
Proof.
  pose proof (proj1 (N2Z.inj_le _ _) (N.shiftr_upper_bound (unsignedN a) (unsignedN s mod 64))) as Bound.
  rewrite N2Z.inj_shiftr,N2Z.inj_mod,!unsignedN_Z in Bound.
  change (Z.shiftr (U a) (U s mod 64)<=U a) in Bound.
  assert (NN : 0<=Z.shiftr (U a) (U s mod 64)) by (apply Z.shiftr_nonneg; apply (proj1 (U_range a))).
  cbn [evalBin]; rewrite U_W,Z.mod_small by (pose proof (U_range a); lia); reflexivity.
Qed.
Lemma shr_bound a s n : U a<Z.of_N n ->
  U (evalBin BShr a s)<Z.of_N (N.succ (N.shiftr (N.pred n) (unsignedN s mod 64))).
Proof.
  intro Bound; assert (Positive : (0<n)%N) by (apply N2Z.inj_lt; pose proof (U_range a); lia).
  rewrite shr_unsigned,N2Z.inj_succ,N2Z.inj_shiftr,N2Z.inj_pred by exact Positive.
  rewrite N2Z.inj_mod,unsignedN_Z; change (Z.shiftr (U a) (U s mod 64)<Z.succ (Z.shiftr (Z.pred (Z.of_N n)) (U s mod 64))).
  assert (Shift : 0<=U s mod 64) by (pose proof (Z.mod_pos_bound (U s) 64 ltac:(lia)); lia).
  rewrite !Z.shiftr_div_pow2 by exact Shift.
  pose proof (Z.pow_pos_nonneg 2 (U s mod 64) ltac:(lia) Shift) as Pow.
  pose proof (Z.div_le_mono (U a) (Z.pred (Z.of_N n)) (2^(U s mod 64)) Pow ltac:(lia)); lia.
Qed.
Lemma add_bound a b x y : U a<Z.of_N x -> U b<Z.of_N y -> (x+y-1<=modulusN)%N ->
  U (evalBin BAdd a b)<Z.of_N (x+y-1)%N.
Proof.
  intros A B M; assert (One : (1<=x+y)%N) by (apply N2Z.inj_le; rewrite N2Z.inj_add; pose proof (U_range a); pose proof (U_range b); lia).
  apply N2Z.inj_le in M; rewrite N2Z.inj_sub,N2Z.inj_add,modulusN_Z in M by exact One.
  rewrite N2Z.inj_sub,N2Z.inj_add by exact One.
  cbn [evalBin]; rewrite add_unsigned,Z.mod_small by (pose proof (U_range a); pose proof (U_range b); lia).
  lia.
Qed.
Print Assumptions shr_bound.
End AguaLBceArithmetic.
