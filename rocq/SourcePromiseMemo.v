(** Memo lookups precede deferred body evaluation. A hit performs no
    query; a miss inserts only after success, using the body's successor
    cache. Eager-map behavior is retained by the surrounding StateT. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SyntaxEquality CachedMap CachedState CachedEntry
 SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticMemo SourcePromiseQueryProgram SourcePromiseState.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseMemo.
Module Q:=SourcePromiseQueryProgram.
Module S:=SourcePromiseState.
Module R:=SourceDiagnosticResult.
Definition unary field(f:nat->Expr->S.CheckCM Expr)d e:S.CheckCM Expr:=fun cache=>
 match CachedMap.get expr_eq_dec(CachedEntry.getUnary field cache)e with
 |Some value=>Q.ret(R.Result(Expr*CachedState.CState))(R.ret(value,cache))
 |None=>Q.bind(R.Result(Expr*CachedState.CState))(R.Result(Expr*CachedState.CState))(f d e cache)(fun result=>
 Q.ret(R.Result(Expr*CachedState.CState))(R.bind result(fun p=>let '(value,after):=p in
 let mp:=CachedEntry.getUnary field after in
 R.ret(value,CachedEntry.setUnary field(CachedEntry.setUnary field after[])(CachedMap.put expr_eq_dec mp e value)))))end.
Definition binary(f:nat->Expr->Expr->S.CheckCM bool)d a b:S.CheckCM bool:=fun cache=>
 match CachedMap.get CachedEntry.exprPairDec(CachedEntry.getBool cache)(a,b)with
 |Some value=>Q.ret(R.Result(bool*CachedState.CState))(R.ret(value,cache))
 |None=>Q.bind(R.Result(bool*CachedState.CState))(R.Result(bool*CachedState.CState))(f d a b cache)(fun result=>
 Q.ret(R.Result(bool*CachedState.CState))(R.bind result(fun p=>let '(value,after):=p in
 let mp:=CachedEntry.getBool after in
 R.ret(value,CachedEntry.setBool(CachedEntry.setBool after[])(CachedMap.put CachedEntry.exprPairDec mp(a,b)value)))))end.
Theorem unary_same fe field f source:(forall d e,S.Same fe(f d e)(source d e))->
 forall d e,S.Same fe(unary field f d e)(SourceDiagnosticMemo.unary field source d e).
Proof.
 intros Same d e cache;unfold S.interpret,unary,SourceDiagnosticMemo.unary.
 destruct(CachedMap.get expr_eq_dec(CachedEntry.getUnary field cache)e);[reflexivity|].
 rewrite Q.bind_interpret;change(R.bind(S.interpret fe(f d e)cache)(fun p=>let '(value,after):=p in
 R.ret(value,CachedEntry.setUnary field(CachedEntry.setUnary field after[])(CachedMap.put expr_eq_dec(CachedEntry.getUnary field after)e value)))=
 R.bind(source d e cache)(fun p=>let '(value,after):=p in
 R.ret(value,CachedEntry.setUnary field(CachedEntry.setUnary field after[])(CachedMap.put expr_eq_dec(CachedEntry.getUnary field after)e value)))).
 rewrite Same;reflexivity.
Qed.
Theorem binary_same fe f source:(forall d a b,S.Same fe(f d a b)(source d a b))->
 forall d a b,S.Same fe(binary f d a b)(SourceDiagnosticMemo.binary source d a b).
Proof.
 intros Same d a b cache;unfold S.interpret,binary,SourceDiagnosticMemo.binary.
 destruct(CachedMap.get CachedEntry.exprPairDec(CachedEntry.getBool cache)(a,b));[reflexivity|].
 rewrite Q.bind_interpret;change(R.bind(S.interpret fe(f d a b)cache)(fun p=>let '(value,after):=p in
 R.ret(value,CachedEntry.setBool(CachedEntry.setBool after[])(CachedMap.put CachedEntry.exprPairDec(CachedEntry.getBool after)(a,b)value)))=
 R.bind(source d a b cache)(fun p=>let '(value,after):=p in
 R.ret(value,CachedEntry.setBool(CachedEntry.setBool after[])(CachedMap.put CachedEntry.exprPairDec(CachedEntry.getBool after)(a,b)value)))).
 rewrite Same;reflexivity.
Qed.
Theorem unary_hit field f d e cache value:CachedMap.get expr_eq_dec(CachedEntry.getUnary field cache)e=Some value->
 unary field f d e cache=Q.ret(R.Result(Expr*CachedState.CState))(R.ret(value,cache)).
Proof. intro Hit;unfold unary;rewrite Hit;reflexivity. Qed.
Theorem binary_hit f d a b cache value:CachedMap.get CachedEntry.exprPairDec(CachedEntry.getBool cache)(a,b)=Some value->
 binary f d a b cache=Q.ret(R.Result(bool*CachedState.CState))(R.ret(value,cache)).
Proof. intro Hit;unfold binary;rewrite Hit;reflexivity. Qed.
End SourcePromiseMemo.
Print Assumptions SourcePromiseMemo.unary_same.
Print Assumptions SourcePromiseMemo.binary_same.
Print Assumptions SourcePromiseMemo.unary_hit.
