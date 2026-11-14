(** Pure Nat.repr from the pinned Lean libraries, before implemented_by and
    native extern replacement. Characters are represented by their codepoints. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanUtf8Encode.
Import ListNotations.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ScanDecimalRender.
Definition digitChar n :=
  if n=?0 then 48 else if n=?1 then 49 else if n=?2 then 50 else
  if n=?3 then 51 else if n=?4 then 52 else if n=?5 then 53 else
  if n=?6 then 54 else if n=?7 then 55 else if n=?8 then 56 else
  if n=?9 then 57 else if n=?10 then 97 else if n=?11 then 98 else
  if n=?12 then 99 else if n=?13 then 100 else if n=?14 then 101 else
  if n=?15 then 102 else 42.
Fixpoint toDigitsCore base fuel n ds := match fuel with
  |0=>ds
  |S fuel=>let d:=digitChar(n mod base)in let q:=n/base in
    if q=?0 then d::ds else toDigitsCore base fuel q(d::ds) end.
Definition digits n := toDigitsCore 10(S n)n[].
Definition reprBytes n := ScanUtf8Encode.encodeList(digits n).
Fixpoint value ds := match ds with
  |[]=>0|d::rest=>(d-48)*10^(length rest)+value rest end.
Lemma digit_small n : n<10 -> digitChar n=48+n.
Proof. do 10 (destruct n as[|n];[reflexivity|]);lia. Qed.
Lemma core_append base fuel n ds :
  toDigitsCore base fuel n ds=toDigitsCore base fuel n []++ds.
Proof.
  revert n ds;induction fuel as[|fuel IH];intros n ds;cbn[toDigitsCore];[reflexivity|].
  destruct(n/base=?0);[reflexivity|].
  rewrite(IH _ (_::ds)),(IH _ [_]);rewrite <- app_assoc;reflexivity.
Qed.
Lemma core_value fuel n ds : n<fuel ->
  value(toDigitsCore 10 fuel n ds)=n*10^(length ds)+value ds.
Proof.
  revert n ds;induction fuel as[|fuel IH];intros n ds Bound;[lia|].
  cbn[toDigitsCore].
  pose proof(Nat.mod_upper_bound n 10 ltac:(lia))as Rem.
  rewrite digit_small by lia.
  pose proof(Nat.div_mod n 10 ltac:(lia))as Decomp.
  destruct(n/10=?0)eqn:Zero.
  - apply Nat.eqb_eq in Zero;cbn[value];nia.
  - apply Nat.eqb_neq in Zero.
    assert(Smaller:n/10<n)by(apply Nat.div_lt;lia).
    rewrite IH by lia;cbn[length value Nat.pow];nia.
Qed.
Theorem digits_value n : value(digits n)=n.
Proof. unfold digits;rewrite core_value by lia;cbn;lia. Qed.
Lemma core_digits fuel n ds : Forall(fun c=>48<=c<=57)ds ->
  Forall(fun c=>48<=c<=57)(toDigitsCore 10 fuel n ds).
Proof.
  revert n ds;induction fuel as[|fuel IH];intros n ds Valid;cbn[toDigitsCore];[exact Valid|].
  pose proof(Nat.mod_upper_bound n 10 ltac:(lia))as Rem.
  rewrite digit_small by lia.
  destruct(n/10=?0);[constructor;[lia|exact Valid]|apply IH;constructor;[lia|exact Valid]].
Qed.
Theorem digits_range n : Forall(fun c=>48<=c<=57)(digits n).
Proof. apply core_digits;constructor. Qed.
Lemma core_nonempty fuel n ds : n<fuel -> toDigitsCore 10 fuel n ds<>[].
Proof.
  revert n ds;induction fuel as[|fuel IH];intros n ds Bound;[lia|].
  cbn[toDigitsCore];destruct(n/10=?0)eqn:E;[discriminate|].
  apply Nat.eqb_neq in E;apply IH.
  assert(Pos:0<n)by(destruct n;[cbn in E;contradiction|lia]).
  pose proof(Nat.div_lt n 10 Pos ltac:(lia));lia.
Qed.
Theorem digits_nonempty n : digits n<>[].
Proof. apply core_nonempty;lia. Qed.
Lemma encode_digit c : 48<=c<=57 -> ScanUtf8Encode.encode c=[c].
Proof.
  intros R;unfold ScanUtf8Encode.encode.
  assert(E:(ZArith.BinInt.Z.leb (BinInt.Z.of_nat c)127%Z)=true)by(apply BinInt.Z.leb_le;lia).
  rewrite E,Nat.mod_small by lia;reflexivity.
Qed.
Theorem repr_bytes n : reprBytes n=digits n.
Proof.
  unfold reprBytes,ScanUtf8Encode.encodeList.
  pose proof(digits_range n)as V;induction V;cbn;[reflexivity|].
  rewrite encode_digit by assumption;cbn;now rewrite IHV.
Qed.
Theorem repr_value n : value(reprBytes n)=n.
Proof. rewrite repr_bytes;apply digits_value. Qed.
End ScanDecimalRender.
Print Assumptions ScanDecimalRender.repr_value.
Print Assumptions ScanDecimalRender.digits_range.
