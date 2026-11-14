(** Exact specialization of the finite-word UTF-8 emitter to the source parser. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaLFrontUtf8Model AguaLFrontUtf8Arithmetic ScanTypes Scan.
Import ListNotations X64Words AguaLFrontUtf8Model AguaLFrontUtf8Arithmetic.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceUtf8.
Lemma nat_lt_z a b : Nat.ltb a b=Z.ltb (Z.of_nat a) (Z.of_nat b).
Proof.
  destruct(Nat.ltb a b) eqn:N;destruct(Z.ltb (Z.of_nat a) (Z.of_nat b)) eqn:Z;try reflexivity;
  apply Nat.ltb_lt in N || apply Nat.ltb_ge in N;
  apply Z.ltb_lt in Z || apply Z.ltb_ge in Z;lia.
Qed.
Lemma nat_le_z a b : Nat.leb a b=Z.leb (Z.of_nat a) (Z.of_nat b).
Proof.
  destruct(Nat.leb a b) eqn:N;destruct(Z.leb (Z.of_nat a) (Z.of_nat b)) eqn:Z;try reflexivity;
  apply Nat.leb_le in N || apply Nat.leb_gt in N;
  apply Z.leb_le in Z || apply Z.leb_gt in Z;lia.
Qed.
Lemma source_utf8_arithmetic n : map Z.of_nat(Scan.utf8Of n)=utf8BytesZ(Z.of_nat n).
Proof.
  unfold Scan.utf8Of,utf8BytesZ;rewrite !nat_lt_z.
  change (Z.of_nat 128) with 128;change (Z.of_nat 2048) with 2048;change (Z.of_nat 65536) with 65536.
  destruct(Z.of_nat n <? 128),(Z.of_nat n <? 2048),(Z.of_nat n <? 65536);cbn [map];
    repeat first[rewrite Nat2Z.inj_add|rewrite Nat2Z.inj_div|rewrite Nat2Z.inj_mod];reflexivity.
Qed.
Theorem front_utf8_source cp : U cp<1114112 ->
 map U(utf8Words cp)=map Z.of_nat(Scan.utf8Of(Z.to_nat(U cp))).
Proof.
  intro Range;rewrite utf8_words_arithmetic by exact Range.
  rewrite source_utf8_arithmetic,Z2Nat.id by exact(proj1(U_range cp));reflexivity.
Qed.
Print Assumptions front_utf8_source.
End AguaLFrontSourceUtf8.
