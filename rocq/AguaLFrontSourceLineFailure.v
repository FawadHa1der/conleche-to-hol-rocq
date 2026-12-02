(** Exhaustive failure branches of the unchanged direct source line parser.
    These are precisely the lexical branches rejected by front_line. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import ScanTypes ScanCursor ScanCursorResult ScanFastLineLoop ScanFastLineNatural.
Import ListNotations ScanTypes ScanCursorResult.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLineFailure.
Theorem cases input cursor tag position:
 ScanFastLineNatural.scanLineFwd input cursor=Failure tag position->
 let start:=ScanCursor.skipWs input cursor in
 start<List.length input/\ScanCursor.byteAt input start<>10/\
 (ScanCursor.byteAt input start<>123\/
  (ScanCursor.byteAt input start=123/\
   ((exists error offset,ScanFastLineLoop.scanLineLoop input(start+1)true 0 0 LPAbsent=Failure error offset)\/
    (exists value inner,ScanFastLineLoop.scanLineLoop input(start+1)true 0 0 LPAbsent=Success value inner/\
     ScanCursor.skipWs input inner<List.length input/\ScanCursor.byteAt input(ScanCursor.skipWs input inner)<>10)))).
Proof.
 intro Run;unfold ScanFastLineNatural.scanLineFwd in Run.
 set(start:=ScanCursor.skipWs input cursor)in *.
 destruct(ScanCursor.byteAt input start=?10)eqn:Newline;[discriminate|].
 destruct(List.length input<=?start)eqn:Outside;[discriminate|].
 split;[apply Nat.leb_gt;exact Outside|split;[apply Nat.eqb_neq;exact Newline|]].
 destruct(ScanCursor.byteAt input start=?123)eqn:Brace;cbn[negb]in Run.
 - right;split;[apply Nat.eqb_eq;exact Brace|].
   destruct(ScanFastLineLoop.scanLineLoop input(start+1)true 0 0 LPAbsent)as[value inner|error offset]eqn:Object.
   + destruct(ScanCursor.byteAt input(ScanCursor.skipWs input inner)=?10)eqn:LastNewline;[discriminate|].
     destruct(List.length input<=?ScanCursor.skipWs input inner)eqn:LastOutside;[discriminate|].
     right;exists value,inner;split;[reflexivity|split;[apply Nat.leb_gt;exact LastOutside|apply Nat.eqb_neq;exact LastNewline]].
   + left;exists error,offset;reflexivity.
 - left;apply Nat.eqb_neq;exact Brace.
Qed.
End AguaLFrontSourceLineFailure.
Print Assumptions AguaLFrontSourceLineFailure.cases.
