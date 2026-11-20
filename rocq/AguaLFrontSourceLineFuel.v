(** Excess semantic fuel cannot change a direct source line-parser result.
    Every recursive index/payload edge has its original progress guard. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorKey ScanCursorValue ScanFastKey
 ScanCursorResult ScanCursorNumber ScanCursorWord ScanCursorLineControl.
Import ListNotations ScanTypes ScanCursorResult.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLineFuel.
Theorem line_enough readers first second b i want kind index pl:
 length b-i<=first->length b-i<=second->
 ScanCursorLineControl.loopFuel readers first b i want kind index pl=
 ScanCursorLineControl.loopFuel readers second b i want kind index pl.
Proof.
 revert second i want kind index pl;induction first as[|first IH];intros second i want kind index pl First Second.
 - destruct second as[|second];[reflexivity|].
   cbn[ScanCursorLineControl.loopFuel];assert(Outside:(i<?length b)=false)by(apply Nat.ltb_ge;lia);rewrite Outside;reflexivity.
 - destruct second as[|second].
   + cbn[ScanCursorLineControl.loopFuel];assert(Outside:(i<?length b)=false)by(apply Nat.ltb_ge;lia);rewrite Outside;reflexivity.
   + cbn[ScanCursorLineControl.loopFuel];destruct(i<?length b)eqn:Inside;[apply Nat.ltb_lt in Inside|reflexivity].
     destruct(Scan.isWs(ScanCursor.byteAt b i));[apply IH;lia|].
     destruct(ScanCursor.byteAt b i=?125);[reflexivity|].
     destruct(ScanCursor.byteAt b i=?44).
     * destruct want;[reflexivity|apply IH;lia].
     * destruct(ScanCursor.byteAt b i=?34);[|reflexivity].
       destruct(negb want);[reflexivity|].
       destruct(ScanCursorKey.keyEnd b(i+1)=?0);[reflexivity|].
       destruct(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))=?i);[reflexivity|].
       destruct(Scan.indexKey(ScanFastKey.keyAt b i(ScanCursorKey.keyEnd b(i+1)-(i+1))))as[ik|].
       -- destruct(negb(kind=?0));[reflexivity|].
          destruct(ScanCursorNumber.numEnd b(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1)))=?
           ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1)));[reflexivity|].
          destruct(i<?ScanCursorNumber.numEnd b(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))))eqn:Progress;
          [apply Nat.ltb_lt in Progress;apply IH;lia|reflexivity].
       -- destruct(readers(ScanFastKey.keyAt b i(ScanCursorKey.keyEnd b(i+1)-(i+1))))as[parse|];[|reflexivity].
          destruct(negb(isAbsent pl));[reflexivity|].
          destruct(parse b(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))))as[payload endpoint|tag position];[|reflexivity].
          destruct(i<?endpoint)eqn:Progress;[apply Nat.ltb_lt in Progress;apply IH;lia|reflexivity].
Qed.
Lemma line_scan_enough readers fuel b i want kind index pl:length b-i<=fuel->
 ScanCursorLineControl.loopFuel readers fuel b i want kind index pl=
 ScanCursorLineControl.scanLoop readers b i want kind index pl.
Proof. intro Enough;unfold ScanCursorLineControl.scanLoop;apply line_enough;lia. Qed.
End AguaLFrontSourceLineFuel.
Print Assumptions AguaLFrontSourceLineFuel.line_enough.
