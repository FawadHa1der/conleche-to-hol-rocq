(** Lazy stored type/value/rule lookups query only on memo misses.
    Exact instantiated expressions, complete errors and updated memo maps
    are preserved, including the missing-rule/non-recursor distinction. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex CachedMap CachedState CachedStored
 SourceDiagnosticResult SourceDiagnosticStored SourcePromiseQueryProgram SourcePromiseState.
Import ListNotations CachedState.
Unset Implicit Arguments.
Module SourcePromiseStored.
Module Q:=SourcePromiseQueryProgram.
Module S:=SourcePromiseState.
Module R:=SourceDiagnosticResult.
Module D:=SourceDiagnosticStored.
Definition typeAt(key:ConstKey):Q.Program(R.Result Expr):=let '(name,levels):=key in
 Q.constant(R.Result Expr)name(fun found=>Q.ret(R.Result Expr)(D.typeAt(fun _=>found)(name,levels))).
Definition valueAt(key:ConstKey):Q.Program(R.Result Expr):=let '(name,levels):=key in
 Q.constant(R.Result Expr)name(fun found=>Q.ret(R.Result Expr)(D.valueAt(fun _=>found)(name,levels))).
Definition rhsAt(key:RuleKey):Q.Program(R.Result Expr):=let '(name,ctor,levels):=key in
 Q.constant(R.Result Expr)name(fun found=>Q.ret(R.Result Expr)(D.rhsAt(fun _=>found)(name,ctor,levels))).
Definition memo{K A}(eqK:forall x y:K,{x=y}+{x<>y})(compute:K->Q.Program(R.Result A))(entries:list(K*A))key:
 Q.Program(R.Result(A*list(K*A))):=match CachedMap.get eqK entries key with
 |Some value=>Q.ret(R.Result(A*list(K*A)))(R.ret(value,entries))
 |None=>Q.bind(R.Result A)(R.Result(A*list(K*A)))(compute key)(fun result=>
 Q.ret(R.Result(A*list(K*A)))(R.bind result(fun value=>R.ret(value,CachedMap.put eqK entries key value))))end.
Definition types name levels:S.CheckCM Expr:=fun cache=>
 Q.bind(R.Result(Expr*list(ConstKey*Expr)))(R.Result(Expr*CState))(memo constKeyDec typeAt(constTyAt cache)(name,levels))(fun result=>
 Q.ret(R.Result(Expr*CState))(R.bind result(fun p=>R.ret(fst p,CachedStored.setTypes cache(snd p))))).
Definition values name levels:S.CheckCM Expr:=fun cache=>
 Q.bind(R.Result(Expr*list(ConstKey*Expr)))(R.Result(Expr*CState))(memo constKeyDec valueAt(constValAt cache)(name,levels))(fun result=>
 Q.ret(R.Result(Expr*CState))(R.bind result(fun p=>R.ret(fst p,CachedStored.setValues cache(snd p))))).
Definition rules name ctor levels:S.CheckCM Expr:=fun cache=>
 Q.bind(R.Result(Expr*list(RuleKey*Expr)))(R.Result(Expr*CState))(memo ruleKeyDec rhsAt(ruleRhsAt cache)(name,ctor,levels))(fun result=>
 Q.ret(R.Result(Expr*CState))(R.bind result(fun p=>R.ret(fst p,CachedStored.setRules cache(snd p))))).
Theorem type_same constants tables key:Q.interpret(R.Result Expr)(typeAt key)constants tables=D.typeAt constants key.
Proof. destruct key as[name levels];reflexivity. Qed.
Theorem value_same constants tables key:Q.interpret(R.Result Expr)(valueAt key)constants tables=D.valueAt constants key.
Proof. destruct key as[name levels];reflexivity. Qed.
Theorem rhs_same constants tables key:Q.interpret(R.Result Expr)(rhsAt key)constants tables=D.rhsAt constants key.
Proof. destruct key as[[name ctor]levels];reflexivity. Qed.
Theorem memo_same K A(eqK:forall x y:K,{x=y}+{x<>y})compute source entries key constants tables:
 (forall k,Q.interpret(R.Result A)(compute k)constants tables=source k)->
 Q.interpret(R.Result(A*list(K*A)))(memo eqK compute entries key)constants tables=D.memo eqK source entries key.
Proof.
 intro Same;unfold memo,D.memo;destruct(CachedMap.get eqK entries key);[reflexivity|].
 rewrite Q.bind_interpret,Same;reflexivity.
Qed.
Theorem types_same fe name levels:S.Same fe(types name levels)(D.types fe name levels).
Proof.
 intro cache;unfold S.interpret,types,D.types;rewrite Q.bind_interpret.
 rewrite(memo_same _ _ constKeyDec typeAt(D.typeAt(SourceIndex.find fe))_ _ _ _(type_same _ _));reflexivity.
Qed.
Theorem values_same fe name levels:S.Same fe(values name levels)(D.values fe name levels).
Proof.
 intro cache;unfold S.interpret,values,D.values;rewrite Q.bind_interpret.
 rewrite(memo_same _ _ constKeyDec valueAt(D.valueAt(SourceIndex.find fe))_ _ _ _(value_same _ _));reflexivity.
Qed.
Theorem rules_same fe name ctor levels:S.Same fe(rules name ctor levels)(D.rules fe name ctor levels).
Proof.
 intro cache;unfold S.interpret,rules,D.rules;rewrite Q.bind_interpret.
 rewrite(memo_same _ _ ruleKeyDec rhsAt(D.rhsAt(SourceIndex.find fe))_ _ _ _(rhs_same _ _));reflexivity.
Qed.
End SourcePromiseStored.
Print Assumptions SourcePromiseStored.types_same.
Print Assumptions SourcePromiseStored.values_same.
Print Assumptions SourcePromiseStored.rules_same.
