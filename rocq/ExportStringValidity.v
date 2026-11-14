(** The byte-to-string fallback introduced by the port cannot occur for a
    literal emitted by the actual complete word64 scanner. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax Frontend ScanTypes Scan ExportC ScanCursorResult ScanFastLine ScanFastLineValidity.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ExportStringValidity.
Theorem literal_value L b start n s next:
 List.length b<Nat.pow 2 64->Forall(fun c=>c<256)b->
 ScanFastLine.scanLine64 b start=Success(LRExpr n(ERStrVal s))next->
 exists chars,Scan.decodeUTF8 s=Some chars /\
 ExportC.exprOf L(ERStrVal s)=inr(ELit(LitStr chars)).
Proof.
 intros Size Bytes Run.
 destruct(ScanFastLineValidity.word64_literal b start n s next Size Bytes Run)as[chars Decoded].
 exists chars;split;[assumption|];cbn[ExportC.exprOf];rewrite Decoded;reflexivity.
Qed.
Theorem literal_apply_no_invalid_string st b start n s next:
 List.length b<Nat.pow 2 64->Forall(fun c=>c<256)b->
 ScanFastLine.scanLine64 b start=Success(LRExpr n(ERStrVal s))next->
 ExportC.applyLine st(LRExpr n(ERStrVal s))<>
 inl(ExportC.ParseFailure ExportC.InvalidStringLiteral).
Proof.
 intros Size Bytes Run.
 destruct(literal_value(ExportC.stateLk st)b start n s next Size Bytes Run)as[chars[_ Value]].
 unfold ExportC.applyLine;rewrite Value.
 unfold ExportC.fresh;destruct(table_bound(st_exprs st)n);discriminate.
Qed.
End ExportStringValidity.
Print Assumptions ExportStringValidity.literal_apply_no_invalid_string.
