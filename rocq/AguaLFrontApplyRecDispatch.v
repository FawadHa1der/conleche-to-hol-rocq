(** Full apply_rec body decomposition into its exact selected actual call.
    Calls below remain executions of the real interpreter, not phase oracles. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontApplyRecCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontApplyRecCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontApplyRecDispatch.
Definition callZero p k name args s : result(signal*state) :=
 match invoke p k name args s with
 |Error e=>Error e
 |Ok(values,after)=>Ok(Returned[W 0],setLoc after 5(hd(W 0)values))end.
Definition applyRecDispatch p k strName numName levelName s :=
 let pl:=locals s 0 in let idx:=locals s 1 in let a:=locals s 2 in let c:=locals s 3 in let d:=locals s 4 in
 if U pl=?0 then Error(Aborted(W 0))else
 if U pl=?7 then Ok(Returned[W 0],s)else
 if (U idx=?U applyRecNone)||(U a=?U applyRecNone)then Error(Aborted applyRecLong)else
 if U pl=?1 then callZero p k strName[idx;a;c;d]s else
 if (U c=?U applyRecNone)&&((U pl=?2)||((U pl=?4)||(U pl=?5)))then Error(Aborted applyRecLong)else
 if U pl=?2 then callZero p k numName[idx;a;c]s else
 callZero p k levelName[idx;sub pl(W 2);a;c]s.
Local Opaque U W word byte invoke.
Theorem apply_rec_dispatch p k strName numName levelName s :
 step p k(applyRecBody strName numName levelName)s=applyRecDispatch p k strName numName levelName s.
Proof.
 unfold applyRecBody,applyRecTail,applyRecDispatch,callZero.
 cbn[step evalC evalE evalCmp evalArgs bind];unfold X64Words.eqb.
 change(U(W 0))with 0;change(U(W 1))with 1;change(U(W 2))with 2;
 change(U(W 4))with 4;change(U(W 5))with 5;change(U(W 7))with 7.
 repeat match goal with |-context[if ?test then _ else _]=>destruct test eqn:?;cbn[bind orb andb evalE evalArgs] end.
 all:try discriminate.
 all:repeat match goal with |-context[evalBin BSub ?x ?y]=>change(evalBin BSub x y)with(sub x y)end.
 all:repeat match goal with |-context[invoke ?prog ?run ?name ?args ?state]=>
 destruct(invoke prog run name args state)as[[values after]|error]eqn:?;cbn[bind setLocs hd tl] end;reflexivity.
Qed.
Print Assumptions apply_rec_dispatch.
End AguaLFrontApplyRecDispatch.
