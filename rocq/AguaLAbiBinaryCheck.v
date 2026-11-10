(** Binary evaluation of the exact finite ABI table checks. The equality
    below justifies computing the concrete check without constructing unary
    naturals for the multi-terabyte slot constants. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import AguaL AguaLFunctionTrees AguaLTable AguaLAbiLayout.
Import ListNotations AguaLFunctionTrees AguaLTable AguaLAbiLayout.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLAbiBinaryCheck.
Definition abiTblCheckZ t := match tbl t with
| None=>true
| Some (a,c)=>(Z.leb (Z.of_nat (tableSaveEnd t)) (Z.of_nat c) &&
    Z.leb (Z.of_nat c+8*Z.of_nat (min64 t (AguaL.tier0 a))) (2^31)) &&
    ((match treeFind (arrayCode (AguaL.tier0 a)) (lmap t) with Some p=>Nat.eqb p (nb t+nw t-1)|None=>false end)
      && Nat.ltb (nb t) (nb t+nw t)) end.
Definition abiTabCheckZ t :=
  ((Nat.eqb (nb t) 2 && Z.leb (Z.of_nat (tableSaveEnd t)) (2^31)) &&
    Z.ltb ((2^35)*Z.of_nat (nslot t)) (2^64)) &&
  forallb (fun x=>Z.ltb (Z.of_nat (snd x)) (2^31)) (mins t) && abiTblCheckZ t.
Lemma nat_leb_Z a b : Nat.leb a b=Z.leb (Z.of_nat a) (Z.of_nat b).
Proof. apply Bool.eq_true_iff_eq; rewrite Nat.leb_le,Z.leb_le; apply Nat2Z.inj_le. Qed.
Lemma nat_ltb_Z a b : Nat.ltb a b=Z.ltb (Z.of_nat a) (Z.of_nat b).
Proof. apply Bool.eq_true_iff_eq; rewrite Nat.ltb_lt,Z.ltb_lt; apply Nat2Z.inj_lt. Qed.
Theorem abi_relative_binary t : abiTblCheckZ t=abiTblOk t.
Proof.
  unfold abiTblCheckZ,abiTblOk; destruct (tbl t) as [[a c]|]; [|reflexivity].
  rewrite !nat_leb_Z,!Nat2Z.inj_add,!Nat2Z.inj_mul,!Nat2Z.inj_pow; reflexivity.
Qed.
Theorem abi_table_binary t : abiTabCheckZ t=abiTabOk t.
Proof.
  assert (Minimum:forallb (fun x=>Z.ltb (Z.of_nat (snd x)) (2^31)) (mins t)=
    forallb (fun x=>Nat.ltb (snd x) (2^31)) (mins t)).
  { induction (mins t) as [|[key value] xs IH]; cbn [forallb snd]; [reflexivity|].
    rewrite IH,nat_ltb_Z,Nat2Z.inj_pow; reflexivity. }
  unfold abiTabCheckZ,abiTabOk; rewrite Minimum,abi_relative_binary.
  rewrite (nat_leb_Z (tableSaveEnd t)),(nat_ltb_Z (abiNeed t)).
  unfold abiNeed,abiSlot; rewrite !Nat2Z.inj_mul,!Nat2Z.inj_pow; reflexivity.
Qed.
Print Assumptions abi_table_binary.
End AguaLAbiBinaryCheck.
