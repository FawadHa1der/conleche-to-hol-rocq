(** Exact byte-mask classification in both pinned Lean UTF8 libraries.
    v4.35.0 names the negative continuation predicate; the pinned nightly
    names its positive complement. Their underlying byte test is identical. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Scan.
Open Scope Z_scope.
Unset Implicit Arguments.
Module ScanUtf8ByteClass.
Definition and8 (c:nat) (mask:Z) : Z := (Z.land (Z.of_nat c) mask) mod 256.
Inductive FirstByte := Invalid | Done | OneMore | TwoMore | ThreeMore.
Definition first (c:nat) : FirstByte :=
  if Z.eqb(and8 c 128)0 then Done
  else if Z.eqb(and8 c 224)192 then OneMore
  else if Z.eqb(and8 c 240)224 then TwoMore
  else if Z.eqb(and8 c 248)240 then ThreeMore
  else Invalid.
Definition continuation c := Z.eqb(and8 c 192)128.
Definition invalidContinuation c := negb(Z.eqb(and8 c 192)128).

Theorem first_range c : (c<256)%nat -> first c=
  if (c<?128)%nat then Done else if(c<?192)%nat then Invalid
  else if(c<?224)%nat then OneMore else if(c<?240)%nat then TwoMore
  else if(c<?248)%nat then ThreeMore else Invalid.
Proof.
  intro H;do 256(destruct c as[|c];[vm_compute;reflexivity|]);lia.
Qed.
Theorem continuation_range c : (c<256)%nat -> continuation c=Scan.cont c.
Proof.
  intro H;do 256(destruct c as[|c];[vm_compute;reflexivity|]);lia.
Qed.
Theorem invalid_complement c : invalidContinuation c=negb(continuation c).
Proof. reflexivity. Qed.

Lemma mask_small c k : 0<=k -> 2^k<=256 -> and8 c (Z.ones k)=Z.of_nat c mod 2^k.
Proof.
  intros K B;unfold and8;rewrite Z.land_ones by exact K.
  apply Z.mod_small;pose proof(Z.pow_pos_nonneg 2 k ltac:(lia)K).
  pose proof(Z.mod_pos_bound(Z.of_nat c)(2^k)ltac:(lia));lia.
Qed.
Lemma mask3 c : and8 c 7=Z.of_nat c mod 8.
Proof. change(and8 c(Z.ones 3)=Z.of_nat c mod 2^3);apply mask_small;lia. Qed.
Lemma mask4 c : and8 c 15=Z.of_nat c mod 16.
Proof. change(and8 c(Z.ones 4)=Z.of_nat c mod 2^4);apply mask_small;lia. Qed.
Lemma mask5 c : and8 c 31=Z.of_nat c mod 32.
Proof. change(and8 c(Z.ones 5)=Z.of_nat c mod 2^5);apply mask_small;lia. Qed.
Lemma mask6 c : and8 c 63=Z.of_nat c mod 64.
Proof. change(and8 c(Z.ones 6)=Z.of_nat c mod 2^6);apply mask_small;lia. Qed.
End ScanUtf8ByteClass.
Print Assumptions ScanUtf8ByteClass.first_range.
Print Assumptions ScanUtf8ByteClass.continuation_range.
