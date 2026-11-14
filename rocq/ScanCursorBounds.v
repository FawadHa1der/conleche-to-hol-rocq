(** Both outcomes retain a bounded, forward cursor. In particular an empty
    erased suffix does not hide an error cursor beyond the input boundary. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorNumber
 ScanCursorObject ScanCursorObjectReaders ScanCursorNatList ScanCursorQuotedNat
 ScanCursorBinderInfo ScanFastString ScanCursorHeader ScanCursorBraced ScanCursorValue.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorBounds.
Definition cursor{A}(r:Result A):nat:=match r with Success _ p|Failure _ p=>p end.
Definition Bounds{A}(b:Bytes)(i:nat)(r:Result A):Prop:=i<=cursor r/\cursor r<=length b.
Definition Reader{A}(read:Bytes->nat->Result A):Prop:=forall b i,i<=length b->Bounds b i(read b i).
Lemma weaken:forall A b i j(r:Result A),i<=j->Bounds b j r->Bounds b i r.
Proof. unfold Bounds;intros;lia. Qed.
Lemma mapped:forall A B(f:A->B)b i r,Bounds b i r->Bounds b i(ScanCursorObject.mapResult f r).
Proof. intros A B f b i[value p|tag p];exact(fun H=>H). Qed.
Lemma skip:forall p b i,i<=length b->i<=ScanCursor.skip p b i/\ScanCursor.skip p b i<=length b.
Proof. intros;pose proof(ScanCursor.skip_bounds p b i);rewrite Nat.max_r in H0 by assumption;exact H0. Qed.
Lemma number_end:forall b i,i<=length b->i<=ScanCursorNumber.numEnd b i/\ScanCursorNumber.numEnd b i<=length b.
Proof.
 intros b i Inside;pose proof(skip Scan.isDigit b i Inside)as Bound.
 unfold ScanCursorNumber.numEnd;destruct(ScanCursor.skipDigits b i=?i);[auto|].
 destruct((ScanCursor.byteAt b i=?48)&&negb(ScanCursor.skipDigits b i=?i+1));[auto|exact Bound].
Qed.
Theorem natural:Reader ScanCursorObjectReaders.natural.
Proof.
 intros b i Inside;unfold ScanCursorObjectReaders.natural;destruct(ScanCursorNumber.numEnd b i=?i);
 [split;cbn[cursor];lia|apply number_end;assumption].
Qed.
Theorem boolean:Reader scanBool.
Proof.
 intros b i Inside;destruct(scanBool b i)as[value p|tag p]eqn:Run.
 - pose proof(scanBool_bounds b i value p Run);split;cbn[cursor];lia.
 - destruct(scanBool_error_position b i tag p Run)as[_ E];subst;split;cbn[cursor];lia.
Qed.
Theorem quoted_nat:Reader ScanCursorQuotedNat.scanQuotedNat.
Proof.
 intros b i Inside;destruct(ScanCursorQuotedNat.scanQuotedNat b i)as[value p|tag p]eqn:Run.
 - pose proof(ScanCursorQuotedNat.success_bounds b i value p Run);split;cbn[cursor];lia.
 - destruct(ScanCursorQuotedNat.error_position b i tag p Run)as[_ E];subst;split;cbn[cursor];lia.
Qed.
Theorem string:Reader ScanFastString.scanString.
Proof.
 intros b i Inside;destruct(ScanFastString.scanString b i)as[value p|tag p]eqn:Run.
 - pose proof(ScanFastString.success_bounds b i value p Run);split;cbn[cursor];lia.
 - pose proof(ScanFastString.error_position b i tag p Run);subst;split;cbn[cursor];lia.
Qed.
Theorem binder:Reader ScanCursorBinderInfo.result.
Proof.
 intros b i Inside;unfold ScanCursorBinderInfo.result;destruct(ScanCursorBinderInfo.scanBinderInfo b i=?0)eqn:Zero.
 - split;cbn[cursor];lia.
 - apply Nat.eqb_neq in Zero;pose proof(ScanCursorBinderInfo.success_bounds b i Zero);split;cbn[cursor];lia.
Qed.
Theorem nat_list:Reader ScanCursorNatList.scanNatList.
Proof.
 intros b i Inside;unfold ScanCursorNatList.scanNatList.
 destruct(ScanCursor.byteAt b i=?91)eqn:Open;[|split;cbn[cursor];lia].
 apply Nat.eqb_eq in Open;pose proof(ScanCursorValue.byte_inside b i 91 ltac:(lia)Open)as Start.
 pose proof(ScanCursorNatList.loopFuel_bounds(length b-S i)b(S i)[]true ltac:(lia))as Bound.
 unfold ScanCursorNatList.scanNatListLoop.
 destruct(ScanCursorNatList.loopFuel(length b-S i)b(S i)[]true);split;cbn[cursor];lia.
Qed.
Theorem header:Reader ScanCursorHeader.scanHeader.
Proof.
 intros b i Inside;unfold ScanCursorHeader.scanHeader.
 destruct(negb(ScanCursor.byteAt b i=?123));[split;cbn[cursor];lia|].
 destruct(ScanCursorBraced.skipBraced b(i+1)0=?0)eqn:Zero;[split;cbn[cursor];lia|].
 apply Nat.eqb_neq in Zero;pose proof(ScanCursorBraced.bounds b(i+1)0 Zero);split;cbn[cursor];lia.
Qed.
End ScanCursorBounds.
Print Assumptions ScanCursorBounds.natural.
Print Assumptions ScanCursorBounds.nat_list.
