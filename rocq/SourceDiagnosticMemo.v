(** The source memo wrappers preserve the complete error payload. Cache
    keys exclude depth/fuel and insertion retains the body's successor map. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SyntaxEquality CachedMap CachedState CachedEntry
 SourceDiagnosticResult SourceDiagnosticState.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticMemo.
Module R:=SourceDiagnosticResult.
Module S:=SourceDiagnosticState.
Definition unary field(f:nat->Expr->S.CheckCM Expr)d e:S.CheckCM Expr:=fun s=>
 match CachedMap.get expr_eq_dec(CachedEntry.getUnary field s)e with
 |Some v=>R.ret(v,s)|None=>R.bind(f d e s)(fun p=>let '(v,out):=p in
 let mp:=CachedEntry.getUnary field out in
 R.ret(v,CachedEntry.setUnary field(CachedEntry.setUnary field out[])(CachedMap.put expr_eq_dec mp e v)))end.
Definition binary(f:nat->Expr->Expr->S.CheckCM bool)d a b:S.CheckCM bool:=fun s=>
 match CachedMap.get CachedEntry.exprPairDec(CachedEntry.getBool s)(a,b)with
 |Some v=>R.ret(v,s)|None=>R.bind(f d a b s)(fun p=>let '(v,out):=p in
 let mp:=CachedEntry.getBool out in
 R.ret(v,CachedEntry.setBool(CachedEntry.setBool out[])(CachedMap.put CachedEntry.exprPairDec mp(a,b)v)))end.
Theorem unary_refines field f g:(forall d e,S.Refines(f d e)(g d e))->
 forall d e,S.Refines(unary field f d e)(CachedEntry.memoEI field g d e).
Proof.
 intros Same d e s;unfold S.erase,unary,CachedEntry.memoEI.
 destruct(CachedMap.get expr_eq_dec(CachedEntry.getUnary field s)e);[reflexivity|].
 rewrite <-(Same d e s);unfold S.erase;destruct(f d e s)as[error|[v out]];reflexivity.
Qed.
Theorem binary_refines f g:(forall d a b,S.Refines(f d a b)(g d a b))->
 forall d a b,S.Refines(binary f d a b)(CachedEntry.memoBI g d a b).
Proof.
 intros Same d a b s;unfold S.erase,binary,CachedEntry.memoBI.
 destruct(CachedMap.get CachedEntry.exprPairDec(CachedEntry.getBool s)(a,b));[reflexivity|].
 rewrite <-(Same d a b s);unfold S.erase;destruct(f d a b s)as[error|[v out]];reflexivity.
Qed.
Theorem unary_failure field f d e s error:unary field f d e s=inl error<->
 CachedMap.get expr_eq_dec(CachedEntry.getUnary field s)e=None /\ f d e s=inl error.
Proof.
 unfold unary;destruct(CachedMap.get expr_eq_dec(CachedEntry.getUnary field s)e)as[v|];
 [split;[discriminate|intros[Bad _];discriminate]|].
 destruct(f d e s)as[reason|[v out]];cbn[R.bind];split;
 [intro Equal;split;[reflexivity|exact Equal]|intros[_ Equal];exact Equal|discriminate|intros[_ Bad];discriminate].
Qed.
End SourceDiagnosticMemo.
Print Assumptions SourceDiagnosticMemo.unary_refines.
Print Assumptions SourceDiagnosticMemo.binary_refines.
Print Assumptions SourceDiagnosticMemo.unary_failure.
