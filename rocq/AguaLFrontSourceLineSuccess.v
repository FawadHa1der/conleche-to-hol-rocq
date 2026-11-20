(** Successful direct source object lines advance inside the physical input
    and cannot produce LRBlank. These facts use the actual recursive parser. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorKey ScanCursorValue
 ScanCursorNumber ScanFastKey ScanCursorLineControl ScanFastLineLoop.
Import ListNotations ScanTypes ScanCursorResult.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLineSuccess.
Theorem line_loop_success readers fuel b i want kind index payload value ending:
 ScanCursorLineControl.loopFuel readers fuel b i want kind index payload=Success value ending->
 i<ending<=List.length b/\value<>LRBlank.
Proof.
 revert i want kind index payload value ending;induction fuel as[|fuel IH];intros i want kind index payload value ending Run;[discriminate|].
 cbn[ScanCursorLineControl.loopFuel]in Run.
 destruct(i<?List.length b)eqn:Inside;[apply Nat.ltb_lt in Inside|discriminate].
 destruct(Scan.isWs(ScanCursor.byteAt b i)).
 - specialize(IH _ _ _ _ _ _ _ Run);intuition lia.
 - destruct(ScanCursor.byteAt b i=?125).
   + destruct(want&&(negb(kind=?0)||negb(isAbsent payload)));[discriminate|].
     destruct payload;destruct kind as[|[|[|[|extra]]]];try discriminate;
     injection Run as Value End;subst value ending.
     all:split;[lia|discriminate].
   + destruct(ScanCursor.byteAt b i=?44).
     * destruct want;[discriminate|];specialize(IH _ _ _ _ _ _ _ Run);intuition lia.
     * destruct(ScanCursor.byteAt b i=?34);[|discriminate];destruct(negb want);[discriminate|].
       destruct(ScanCursorKey.keyEnd b(i+1)=?0);[discriminate|].
       destruct(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))=?i);[discriminate|].
       destruct(Scan.indexKey(ScanFastKey.keyAt b i(ScanCursorKey.keyEnd b(i+1)-(i+1))))as[ik|].
       -- destruct(negb(kind=?0));[discriminate|].
          destruct(ScanCursorNumber.numEnd b(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1)))=?
           ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1)));[discriminate|].
          destruct(i<?ScanCursorNumber.numEnd b(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))))eqn:Advance;[|discriminate].
          apply Nat.ltb_lt in Advance;specialize(IH _ _ _ _ _ _ _ Run);intuition lia.
       -- destruct(readers(ScanFastKey.keyAt b i(ScanCursorKey.keyEnd b(i+1)-(i+1))))as[parse|];[|discriminate].
          destruct(negb(isAbsent payload));[discriminate|].
          destruct(parse b(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))))as[pl e|tag position];[|discriminate].
          destruct(i<?e)eqn:Advance;[|discriminate].
          apply Nat.ltb_lt in Advance;specialize(IH _ _ _ _ _ _ _ Run);intuition lia.
Qed.
Theorem line_source_success b i want kind index payload value ending:
 ScanFastLineLoop.scanLineLoop b i want kind index payload=Success value ending->
 i<ending<=List.length b/\value<>LRBlank.
Proof.
 unfold ScanFastLineLoop.scanLineLoop;rewrite ScanFastLineLoop.loop_spec;apply line_loop_success.
Qed.
End AguaLFrontSourceLineSuccess.
Print Assumptions AguaLFrontSourceLineSuccess.line_source_success.
