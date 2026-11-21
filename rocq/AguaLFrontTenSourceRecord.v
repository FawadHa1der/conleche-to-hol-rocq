(** All ten expression records, with the full quoted-number span retained for
    arbitrary-precision literal construction by the original source. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Frontend ScanTypes X64Words AguaL AguaLArenaExprGraph AguaLArenaExprSyntax AguaLFrontLiteralSource AguaLFrontSevenSourceState AguaLFrontEightSourceState
 AguaLFrontSourcePayloadNatural AguaLFrontSourceLinePayload AguaLFrontSourceLineResultPayload AguaLFrontNatSpanLinePayload AguaLFrontNatSpanLineResultPayload.
Import ListNotations X64Words AguaL AguaLArenaExprGraph AguaLArenaExprSyntax AguaLFrontLiteralSource AguaLFrontSevenSourceState AguaLFrontEightSourceState
 AguaLFrontSourcePayloadNatural AguaLFrontSourceLinePayload AguaLFrontSourceLineResultPayload AguaLFrontNatSpanLinePayload AguaLFrontNatSpanLineResultPayload.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontTenSourceRecord.
Inductive tenExprRecord:=TenEarlier(record:eightExprRecord)|TenLiteral(literal:exprLiteral).
Definition literalScanRecord literal:=match literal with ExprNat n=>ScanTypes.ERNatVal n|ExprString text=>ScanTypes.ERStrVal text end.
Definition literalFrontendLine i literal:=match literal with ExprNat n=>LRExprNatVal i n|ExprString text=>LRExprStrVal i text end.
Definition tenScanRecord record:=match record with TenEarlier r=>eightScanRecord r|TenLiteral l=>literalScanRecord l end.
Definition tenFrontendLine i record:=match record with TenEarlier r=>eightFrontendLine i r|TenLiteral l=>literalFrontendLine i l end.
Theorem natspan_eight_payload m i record tag index a b c:
 NatSpanOutputWords m(ScanTypes.LRExpr i(eightScanRecord record))tag index a b c->
 LineOutputWords m(ScanTypes.LRExpr i(eightScanRecord record))tag index a b c.
Proof.
 destruct record as[[n|u|k x y|k x y z]|name us];try destruct k;exact(fun H=>H).
Qed.
Theorem natspan_literal_payload m i literal tag index a b c:
 NatSpanOutputWords m(ScanTypes.LRExpr i(literalScanRecord literal))tag index a b c->
 NaturalValue index i /\tag=sourceLiteralTag literal /\SourceLiteralSpan m b c literal.
Proof. destruct literal;cbn[NatSpanOutputWords literalScanRecord NatSpanPayloadWords sourceLiteralTag sourceLiteralIsString SourceLiteralSpan];tauto. Qed.
Theorem literal_frontend_apply st i literal:table_bound(st_exprs st)i=false->
 applyLine st(literalFrontendLine i literal)=inr(mkStateD(st_names st)(st_levels st)((i,Syntax.ELit(literalToSyntax literal))::st_exprs st)(st_decls st)).
Proof. intro Fresh;destruct literal;cbn[literalFrontendLine applyLine literalToSyntax];rewrite Fresh;reflexivity. Qed.
End AguaLFrontTenSourceRecord.
Print Assumptions AguaLFrontTenSourceRecord.natspan_literal_payload.
