(** A successfully parsed numeric list cannot wrap its emitted word count:
    every element consumes input before the closing byte. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorNumber ScanCursorWord ScanCursorResult ScanCursorNatList.
Import ListNotations ScanTypes ScanCursorResult.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLinePairBounds.
Lemma natural_loop_count fuel b i acc want values ending:length acc<=i->
 ScanCursorNatList.loopFuel fuel b i acc want=Success values ending->length values<ending.
Proof.
 revert i acc want;induction fuel as[|fuel IH];intros i acc want Count;[discriminate|].
 cbn[ScanCursorNatList.loopFuel];destruct(i<?length b);[|discriminate].
 destruct(Scan.isWs(ScanCursor.byteAt b i));[apply IH;lia|].
 destruct(ScanCursor.byteAt b i=?93).
 - destruct(want&&negb(length acc=?0));[discriminate|].
   intro Run;inversion Run;subst;rewrite length_rev;lia.
 - destruct(ScanCursor.byteAt b i=?44).
   + destruct want;[discriminate|apply IH;lia].
   + destruct(Scan.isDigit(ScanCursor.byteAt b i));[|discriminate].
     destruct(negb want);[discriminate|].
     destruct(ScanCursorNumber.numEnd b i=?i);[discriminate|].
     destruct(i<?ScanCursorNumber.numEnd b i)eqn:Progress;[|discriminate].
     apply Nat.ltb_lt in Progress;apply IH;cbn[length];lia.
Qed.
Theorem natural_list_count b i values ending:ScanCursorNatList.scanNatList b i=Success values ending->length values<ending.
Proof.
 unfold ScanCursorNatList.scanNatList;destruct(ScanCursor.byteAt b i=?91);[|discriminate].
 unfold ScanCursorNatList.scanNatListLoop;apply natural_loop_count;cbn;lia.
Qed.
End AguaLFrontSourceLinePairBounds.
Print Assumptions AguaLFrontSourceLinePairBounds.natural_list_count.
