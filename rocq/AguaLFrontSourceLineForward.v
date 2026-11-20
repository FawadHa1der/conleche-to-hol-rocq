(** Successful whole source lines expose the exact object parser and final
    whitespace/newline checks. No parser-call observation is required. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes ScanCursor ScanCursorResult ScanFastLineLoop ScanFastLineNatural
 AguaLFrontSourceLineSuccess.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontSourceLineSuccess.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLineForward.
Definition SourceLineEnd b inner ending :=
 let stop:=ScanCursor.skipWs b inner in
 (stop<List.length b/\ScanCursor.byteAt b stop=10/\ending=stop+1)\/
 (List.length b<=stop/\ending=0).
Theorem line_forward_source b index value ending:
 ScanFastLineNatural.scanLineFwd b index=Success value ending->value<>LRBlank->
 let start:=ScanCursor.skipWs b index in
 start<List.length b/\ScanCursor.byteAt b start=123/\exists inner,
 ScanFastLineLoop.scanLineLoop b(start+1)true 0 0 LPAbsent=Success value inner/\
 start+1<inner<=List.length b/\SourceLineEnd b inner ending.
Proof.
 unfold ScanFastLineNatural.scanLineFwd;set(start:=ScanCursor.skipWs b index).
 destruct(ScanCursor.byteAt b start=?10);[intros Run Nonblank;injection Run as Value End;congruence|].
 destruct(List.length b<=?start)eqn:Inside;[intros Run Nonblank;injection Run as Value End;congruence|].
 apply Nat.leb_gt in Inside.
 destruct(ScanCursor.byteAt b start=?123)eqn:Brace;cbn[negb];[|discriminate];apply Nat.eqb_eq in Brace.
 destruct(ScanFastLineLoop.scanLineLoop b(start+1)true 0 0 LPAbsent)as[line inner|tag position]eqn:Parsed;[|discriminate].
 destruct(line_source_success b(start+1)true 0 0 LPAbsent line inner Parsed)as[Bounds Nonblank].
 set(stop:=ScanCursor.skipWs b inner).
 destruct(ScanCursor.byteAt b stop=?10)eqn:Newline.
 - apply Nat.eqb_eq in Newline;intros Run _;injection Run as Value End;subst line ending.
   split;[exact Inside|];split;[exact Brace|];exists inner;split;[reflexivity|];split;[exact Bounds|].
   left;fold stop;split;[|auto].
   destruct(Nat.lt_ge_cases stop(List.length b));[assumption|].
   unfold ScanCursor.byteAt in Newline;rewrite nth_overflow in Newline by assumption;discriminate.
 - destruct(List.length b<=?stop)eqn:Outside;[|discriminate];apply Nat.leb_le in Outside.
   intros Run _;injection Run as Value End;subst line ending.
   split;[exact Inside|];split;[exact Brace|];exists inner;split;[reflexivity|];split;[exact Bounds|].
   right;fold stop;auto.
Qed.
End AguaLFrontSourceLineForward.
Print Assumptions AguaLFrontSourceLineForward.line_forward_source.
