(** Literal source cases carry the exact parsed natural or string span;
    constructor tags and physical meanings are computed from that case. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaExprGraph AguaLFrontNatLiteralSpan AguaLFrontSourceStringPayload.
Import X64Words AguaL AguaLArenaExprGraph AguaLFrontNatLiteralSpan AguaLFrontSourceStringPayload.
Unset Implicit Arguments.
Module AguaLFrontLiteralSource.
Definition sourceLiteralIsString literal:=match literal with ExprNat _=>false|ExprString _=>true end.
Definition sourceLiteralTag literal:=if sourceLiteralIsString literal then W 17 else W 16.
Definition SourceLiteralSpan m b c literal:=match literal with ExprNat n=>NatLiteralSpan m b c n|ExprString text=>StringSpan m b c text end.
End AguaLFrontLiteralSource.
