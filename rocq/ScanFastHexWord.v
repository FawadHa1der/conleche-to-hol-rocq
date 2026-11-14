(** Exact UInt32 operations used by the indexed source scanner. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScalarBitPacking.
Import ListNotations ScanTypes.
Open Scope Z_scope.
Unset Implicit Arguments.
Module ScanFastHexWord.
Definition width : Z := 2^32.
Definition wrap (v : Z) : Z := v mod width.
Definition shl (v n : Z) : Z := wrap (Z.shiftl v (n mod 32)).
Definition bor (a b : Z) : Z := wrap (Z.lor a b).
Definition hexVal (c : nat) : option Z :=
  if Scan.inRange 48 57 c then Some (wrap (Z.of_nat c - 48))
  else if Scan.inRange 97 102 c then Some (wrap (Z.of_nat c - 87))
  else if Scan.inRange 65 70 c then Some (wrap (Z.of_nat c - 55))
  else None.
Definition pack3 a b c := bor (bor (shl a 8) (shl b 4)) c.
Definition pack4 a b c d := bor (bor (bor (shl a 12) (shl b 8)) (shl c 4)) d.
Definition hex3 (b : Bytes) (j : nat) : option Z :=
  match hexVal (ScanCursor.byteAt b j),hexVal (ScanCursor.byteAt b (j+1)),
      hexVal (ScanCursor.byteAt b (j+1+1)) with
  | Some a,Some c,Some d => Some (pack3 a c d)
  | _,_,_ => None
  end.
Definition hex4 (b : Bytes) (j : nat) : option Z :=
  match hexVal (ScanCursor.byteAt b j),hexVal (ScanCursor.byteAt b (j+1)),
      hexVal (ScanCursor.byteAt b (j+1+1)),hexVal (ScanCursor.byteAt b (j+1+1+1)) with
  | Some a,Some c,Some d,Some e => Some (pack4 a c d e)
  | _,_,_,_ => None
  end.

Lemma range_bounds lo hi c : Scan.inRange lo hi c = true -> (lo <= c <= hi)%nat.
Proof.
  unfold Scan.inRange; rewrite andb_true_iff; intros [L H].
  apply Nat.leb_le in L,H; auto.
Qed.

Lemma sub_exact c n : (n <= c)%nat -> Z.of_nat c - Z.of_nat n < width ->
  wrap (Z.of_nat c - Z.of_nat n) = Z.of_nat (c-n).
Proof.
  intros L H; unfold wrap; rewrite Z.mod_small by lia.
  rewrite Nat2Z.inj_sub by exact L; reflexivity.
Qed.

Theorem hexVal_refines c : hexVal c = option_map Z.of_nat (Scan.hexVal c).
Proof.
  unfold hexVal,Scan.hexVal.
  destruct (Scan.inRange 48 57 c) eqn:D.
  - apply range_bounds in D; cbn [option_map]; f_equal.
    change (wrap (Z.of_nat c - Z.of_nat 48) = Z.of_nat (c-48)).
    apply sub_exact; unfold width; lia.
  - destruct (Scan.inRange 97 102 c) eqn:L;
      destruct (Scan.inRange 65 70 c) eqn:U; cbn [option_map]; try reflexivity.
    + apply range_bounds in L,U; lia.
    + apply range_bounds in L; f_equal.
      change (wrap (Z.of_nat c - Z.of_nat 87) = Z.of_nat (c-87)).
      apply sub_exact; unfold width; lia.
    + apply range_bounds in U; f_equal.
      change (wrap (Z.of_nat c - Z.of_nat 55) = Z.of_nat (c-55)).
      apply sub_exact; unfold width; lia.
Qed.

Lemma shl_small v n : 0 <= n < 32 -> 0 <= v*2^n < width -> shl v n = v*2^n.
Proof.
  intros N V; unfold shl,wrap. rewrite (Z.mod_small n 32) by lia.
  rewrite Z.shiftl_mul_pow2 by lia; apply Z.mod_small; exact V.
Qed.

Lemma bor_radix high low shift : 0 <= shift -> 0 <= low < 2^shift ->
  0 <= high*2^shift+low < width -> bor (high*2^shift) low = high*2^shift+low.
Proof.
  intros S L B; unfold bor,wrap; rewrite ScalarBitPacking.radix_or by assumption.
  apply Z.mod_small; exact B.
Qed.

Theorem pack3_exact a b c : 0<=a<16 -> 0<=b<16 -> 0<=c<16 ->
  pack3 a b c = a*256+b*16+c.
Proof.
  intros A B C; unfold pack3.
  rewrite (shl_small a 8), (shl_small b 4) by (unfold width; lia).
  rewrite (bor_radix a (b*2^4) 8) by (unfold width; lia).
  replace (a*2^8+b*2^4) with ((a*16+b)*2^4) by ring.
  rewrite (bor_radix (a*16+b) c 4) by (unfold width; lia); ring.
Qed.

Theorem pack4_exact a b c d : 0<=a<16 -> 0<=b<16 -> 0<=c<16 -> 0<=d<16 ->
  pack4 a b c d = a*4096+b*256+c*16+d.
Proof.
  intros A B C D; unfold pack4.
  rewrite (shl_small a 12), (shl_small b 8), (shl_small c 4) by (unfold width; lia).
  rewrite (bor_radix a (b*2^8) 12) by (unfold width; lia).
  replace (a*2^12+b*2^8) with ((a*16+b)*2^8) by ring.
  rewrite (bor_radix (a*16+b) (c*2^4) 8) by (unfold width; lia).
  replace ((a*16+b)*2^8+c*2^4) with (((a*16+b)*16+c)*2^4) by ring.
  rewrite (bor_radix ((a*16+b)*16+c) d 4) by (unfold width; lia); ring.
Qed.

End ScanFastHexWord.
Print Assumptions ScanFastHexWord.hexVal_refines.
Print Assumptions ScanFastHexWord.pack4_exact.
