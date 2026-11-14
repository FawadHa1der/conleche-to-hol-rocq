(** Successful library decoding determines the actual cursor advance.
    Char.utf8Size and UInt8.utf8ByteSize are separately transcribed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanUtf8ByteClass ScanUtf8Assembly ScanUtf8Checked ScanUtf8List.
Import ListNotations.
Open Scope Z_scope.
Unset Implicit Arguments.
Module ScanUtf8Size.
Definition charSize cp : nat := if Z.of_nat cp<=?127 then 1%nat else
  if Z.of_nat cp<=?2047 then 2%nat else if Z.of_nat cp<=?65535 then 3%nat else 4%nat.
Definition byteSize c : nat :=
  if Z.eqb(ScanUtf8ByteClass.and8 c 128)0 then 1%nat else
  if Z.eqb(ScanUtf8ByteClass.and8 c 224)192 then 2%nat else
  if Z.eqb(ScanUtf8ByteClass.and8 c 240)224 then 3%nat else 4%nat.
Definition classSize c : nat := match c with
  | ScanUtf8ByteClass.Invalid=>0%nat |ScanUtf8ByteClass.Done=>1%nat
  | ScanUtf8ByteClass.OneMore=>2%nat |ScanUtf8ByteClass.TwoMore=>3%nat
  | ScanUtf8ByteClass.ThreeMore=>4%nat end.
Lemma byteSize_class c : ScanUtf8ByteClass.first c<>ScanUtf8ByteClass.Invalid ->
  byteSize c=classSize(ScanUtf8ByteClass.first c).
Proof.
  unfold byteSize,ScanUtf8ByteClass.first.
  repeat match goal with|-context[if ?b then _ else _]=>destruct b end;
    cbn [classSize];congruence.
Qed.
Lemma bounds2 w x cp : ScanUtf8Checked.assemble2 w x=Some cp -> 128<=cp<2048.
Proof.
  unfold ScanUtf8Checked.assemble2;destruct(ScanUtf8ByteClass.invalidContinuation x);[discriminate|].
  destruct(ScanUtf8Assembly.assemble2 w x<?128)eqn:H;[discriminate|].
  intro E;inversion E;subst cp;apply Z.ltb_ge in H.
  rewrite ScanUtf8Assembly.assemble2_exact.
  pose proof(Z.mod_pos_bound(Z.of_nat w)32 ltac:(lia));pose proof(Z.mod_pos_bound(Z.of_nat x)64 ltac:(lia)).
  rewrite ScanUtf8Assembly.assemble2_exact in H;lia.
Qed.
Lemma bounds3 w x y cp : ScanUtf8Checked.assemble3 w x y=Some cp -> 2048<=cp<65536.
Proof.
  unfold ScanUtf8Checked.assemble3;
    destruct(ScanUtf8ByteClass.invalidContinuation x||ScanUtf8ByteClass.invalidContinuation y);[discriminate|].
  destruct(ScanUtf8Assembly.assemble3 w x y<?2048)eqn:H;[discriminate|].
  destruct((55296<=?ScanUtf8Assembly.assemble3 w x y)&&(ScanUtf8Assembly.assemble3 w x y<=?57343));[discriminate|].
  intro E;inversion E;subst cp;apply Z.ltb_ge in H.
  rewrite ScanUtf8Assembly.assemble3_exact in H|-*.
  pose proof(Z.mod_pos_bound(Z.of_nat w)16 ltac:(lia));pose proof(Z.mod_pos_bound(Z.of_nat x)64 ltac:(lia));
    pose proof(Z.mod_pos_bound(Z.of_nat y)64 ltac:(lia));lia.
Qed.
Lemma bounds4 w x y z cp : ScanUtf8Checked.assemble4 w x y z=Some cp -> 65536<=cp<=1114111.
Proof.
  unfold ScanUtf8Checked.assemble4;
    destruct(ScanUtf8ByteClass.invalidContinuation x||ScanUtf8ByteClass.invalidContinuation y||
      ScanUtf8ByteClass.invalidContinuation z);[discriminate|].
  destruct(ScanUtf8Assembly.assemble4 w x y z<?65536)eqn:H;[discriminate|].
  destruct(1114111<?ScanUtf8Assembly.assemble4 w x y z)eqn:J;[discriminate|].
  intro E;inversion E;subst cp;apply Z.ltb_ge in H,J;lia.
Qed.
Lemma size1 cp : (cp<128)%nat -> charSize cp=1%nat.
Proof. intro H;unfold charSize;assert(E:(Z.of_nat cp<=?127)=true)by(apply Z.leb_le;lia);rewrite E;reflexivity. Qed.
Lemma size2 cp : 128<=cp<2048 -> charSize(Z.to_nat cp)=2%nat.
Proof. intro H;unfold charSize;rewrite Z2Nat.id by lia;ScanUtf8Checked.bool_cases. Qed.
Lemma size3 cp : 2048<=cp<65536 -> charSize(Z.to_nat cp)=3%nat.
Proof. intro H;unfold charSize;rewrite Z2Nat.id by lia;ScanUtf8Checked.bool_cases. Qed.
Lemma size4 cp : 65536<=cp -> charSize(Z.to_nat cp)=4%nat.
Proof. intro H;unfold charSize;rewrite Z2Nat.id by lia;ScanUtf8Checked.bool_cases. Qed.

Theorem step_size a rest cp n : (a<256)%nat -> ScanUtf8List.step(a::rest)=Some(cp,n) ->
  charSize cp=n /\ byteSize a=n.
Proof.
  intros A;unfold ScanUtf8List.step;destruct(ScanUtf8ByteClass.first a)eqn:Class;try discriminate.
  - intro E;inversion E;subst cp n;split.
    + apply size1;rewrite ScanUtf8ByteClass.first_range in Class by exact A.
      destruct(a<?128)%nat eqn:H;[apply Nat.ltb_lt;exact H|].
      destruct(a<?192)%nat,(a<?224)%nat,(a<?240)%nat,(a<?248)%nat;discriminate.
    + rewrite byteSize_class by congruence;rewrite Class;reflexivity.
  - destruct rest as[|b rest];[discriminate|];destruct(ScanUtf8Checked.assemble2 a b)eqn:V;
      cbn [option_map];[|discriminate];intro E;inversion E;subst cp n;split.
    + apply size2;eapply bounds2;exact V.
    + rewrite byteSize_class by congruence;rewrite Class;reflexivity.
  - destruct rest as[|b rest];[discriminate|];destruct rest as[|c rest];[discriminate|];
      destruct(ScanUtf8Checked.assemble3 a b c)eqn:V;cbn [option_map];[|discriminate];
      intro E;inversion E;subst cp n;split.
    + apply size3;eapply bounds3;exact V.
    + rewrite byteSize_class by congruence;rewrite Class;reflexivity.
  - destruct rest as[|b rest];[discriminate|];destruct rest as[|c rest];[discriminate|];
      destruct rest as[|d rest];[discriminate|];destruct(ScanUtf8Checked.assemble4 a b c d)eqn:V;
      cbn [option_map];[|discriminate];intro E;inversion E;subst cp n;split.
    + apply size4;pose proof(bounds4 a b c d z V);lia.
    + rewrite byteSize_class by congruence;rewrite Class;reflexivity.
Qed.
End ScanUtf8Size.
Print Assumptions ScanUtf8Size.step_size.
