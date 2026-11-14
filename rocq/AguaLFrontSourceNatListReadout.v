(** Dropping parsed natural values from the real source list scanner leaves
    exactly the count/cursor model. No numeric value bound is needed here. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Scan ScanCursor ScanCursorResult ScanCursorNumber ScanCursorWord ScanCursorNatList
 AguaLFrontSourceNatListModel.
Import ListNotations ScanCursorResult AguaLFrontSourceNatListModel.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceNatListReadout.
Theorem list_source_readout fuel b i acc want values:
 listSourceFuel fuel b i(length acc)want=Some values ->
 values=sourceListWords(ScanCursorNatList.loopFuel fuel b i acc want).
Proof.
 revert i acc want;induction fuel as[|fuel IH];intros i acc want Run;[discriminate|].
 cbn[listSourceFuel]in Run;unfold listSourceNext in Run;cbn[ScanCursorNatList.loopFuel].
 destruct(i<?length b);[|inversion Run;reflexivity].
 destruct(Scan.isWs(ScanCursor.byteAt b i));[apply IH;exact Run|].
 destruct(ScanCursor.byteAt b i=?93).
 - destruct(want&&negb(length acc=?0));inversion Run;subst;cbn[sourceListWords];rewrite ?rev_length;reflexivity.
 - destruct(ScanCursor.byteAt b i=?44).
   + destruct want;[inversion Run;reflexivity|apply IH;exact Run].
   + destruct(Scan.isDigit(ScanCursor.byteAt b i));[|inversion Run;reflexivity].
     destruct want;cbn[negb]in *;[|inversion Run;reflexivity].
     destruct(ScanCursorNumber.numEnd b i=?i);[inversion Run;reflexivity|].
     destruct(i<?ScanCursorNumber.numEnd b i);[|inversion Run;reflexivity].
     apply IH;exact Run.
Qed.
Theorem list_enough first second b i acc want:length b-i<=first ->length b-i<=second ->
 ScanCursorNatList.loopFuel first b i acc want=ScanCursorNatList.loopFuel second b i acc want.
Proof.
 revert second i acc want;induction first as[|first IH];intros second i acc want First Second.
 - destruct second;[reflexivity|];cbn[ScanCursorNatList.loopFuel];
   assert(Outside:(i<?length b)=false)by(apply Nat.ltb_ge;lia);rewrite Outside;reflexivity.
 - destruct second.
   + cbn[ScanCursorNatList.loopFuel];assert(Outside:(i<?length b)=false)by(apply Nat.ltb_ge;lia);rewrite Outside;reflexivity.
   + cbn[ScanCursorNatList.loopFuel];destruct(i<?length b)eqn:Inside;[apply Nat.ltb_lt in Inside|reflexivity].
     destruct(Scan.isWs(ScanCursor.byteAt b i));[apply IH;lia|].
     destruct(ScanCursor.byteAt b i=?93);[reflexivity|].
     destruct(ScanCursor.byteAt b i=?44);[destruct want;[reflexivity|apply IH;lia]|].
     destruct(Scan.isDigit(ScanCursor.byteAt b i));[|reflexivity].
     destruct want;cbn[negb];[|reflexivity].
     destruct(ScanCursorNumber.numEnd b i=?i);[reflexivity|].
     destruct(i<?ScanCursorNumber.numEnd b i)eqn:Progress;[apply Nat.ltb_lt in Progress;apply IH;lia|reflexivity].
Qed.
End AguaLFrontSourceNatListReadout.
Print Assumptions AguaLFrontSourceNatListReadout.list_source_readout.
