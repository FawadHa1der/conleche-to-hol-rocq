(** A blank result from the actual source scanner arises only from a
    newline or the end of input after horizontal whitespace. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanFastLineLoop ScanFastLineNatural AguaLFrontSourceLineSuccess.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontSourceLineSuccess.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceBlank.
Definition SourceBlankEnd input cursor ending:=
 let start:=ScanCursor.skipWs input cursor in
 (start<List.length input /\ScanCursor.byteAt input start=10 /\ending=start+1) \/
 (List.length input<=start /\ending=0).
Theorem source_line_blank input cursor ending:
 ScanFastLineNatural.scanLineFwd input cursor=Success LRBlank ending->SourceBlankEnd input cursor ending.
Proof.
 unfold ScanFastLineNatural.scanLineFwd,SourceBlankEnd;set(start:=ScanCursor.skipWs input cursor).
 destruct(ScanCursor.byteAt input start=?10)eqn:Newline.
 - apply Nat.eqb_eq in Newline;intro Run;injection Run as End;subst ending;left;split;[|auto].
   destruct(Nat.lt_ge_cases start(List.length input));[assumption|].
   unfold ScanCursor.byteAt in Newline;rewrite nth_overflow in Newline by assumption;discriminate.
 - destruct(List.length input<=?start)eqn:Outside.
   + apply Nat.leb_le in Outside;intro Run;injection Run as End;subst ending;right;auto.
   + destruct(ScanCursor.byteAt input start=?123);cbn[negb];[|discriminate].
     destruct(ScanFastLineLoop.scanLineLoop input(start+1)true 0 0 LPAbsent)as[line inner|tag position]eqn:Parsed;[|discriminate].
     destruct(line_source_success input(start+1)true 0 0 LPAbsent line inner Parsed)as[Bounds Nonblank].
     destruct(ScanCursor.byteAt input(ScanCursor.skipWs input inner)=?10);[|destruct(List.length input<=?ScanCursor.skipWs input inner)];try discriminate;
     intro Run;injection Run as Same End;subst line;contradiction.
Qed.
Theorem source_blank_progress input cursor ending:
 cursor<List.length input->SourceBlankEnd input cursor ending->
 ending=0 \/cursor<ending<=List.length input.
Proof.
 intros Inside End;unfold SourceBlankEnd in End.
 pose proof(ScanCursor.skip_bounds Scan.isWs input cursor)as[Low High].
 unfold ScanCursor.skipWs in End;destruct End as[[Before[Newline Last]]|[Outside Last]];[right|left];lia.
Qed.
End AguaLFrontSourceBlank.
Print Assumptions AguaLFrontSourceBlank.source_line_blank.
