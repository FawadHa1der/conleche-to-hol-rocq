(** The actual pi_result_d recursion returns a handle denoting the source
    telescope result and derives its traversal bound from successful calls. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ExportC X64Words X64CompilerBin AguaL AguaLStage
 AguaLArenaHandleTagTable AguaLArenaExprObservation AguaLArenaExprMeaningExtension
 AguaLFirstCallAccepted AguaLExprViewCode AguaLExprViewMeaning AguaLInductiveTelescope.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
 AguaLArenaHandleTagTable AguaLArenaExprObservation AguaLArenaExprMeaningExtension
 AguaLFirstCallAccepted AguaLExprViewCode AguaLExprViewMeaning AguaLInductiveTelescope.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInductivePiResult.
Definition piResultBody:=
 Seq(Ite(Compare Eq(Var 0)(Const(W 0)))(Stop(Const(W 0)))Skip)
 (Seq(Call[2%nat;3%nat;4%nat;5%nat]"e_view"[Var 1])
 (Seq(Ite(Compare Eq(Var 2)(Const(W 6)))
 (Seq(Call[6%nat]"pi_result_d"[Binary BSub(Var 0)(Const(W 1));Var 4])(Return[Var 6]))Skip)(Return[Var 1]))).
Definition exactPiResult:=FunDecl 2 7 piResultBody.
Local Opaque U W add sub eqb exec invoke.
Theorem pi_result p fuel:
 lookup p "e_view"=Some(exactExprView arenaTagTable)->lookup p "pi_result_d"=Some exactPiResult->
 forall names levels lists graph s budget h value returned final,
 ExprObserved graph(heap s)->FrontExprMeaning names levels lists graph h value->
 invoke p(exec p fuel)"pi_result_d"[budget;h]s=Ok(returned,final)->
 final=s/\exists result,returned=[result]/\FrontExprMeaning names levels lists graph result(ExportC.piResult value)/\
 Z.of_nat(ExportC.indPiTeleLen value)<U budget.
Proof.
 intros ViewLookup Lookup;induction fuel as[|fuel IH];intros names levels lists graph s budget h value returned final Observed Meaning Run.
 - exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run).
 - apply invoke_body with(fd:=exactPiResult)in Run;[|exact Lookup].
   destruct Run as[signal[last[Body[Returned Final]]]].
   change(step p(exec p fuel)piResultBody(State(heap s)(localsInit[budget;h]))=Ok(signal,last))in Body.
   unfold piResultBody in Body;cbn[step evalC evalCmp evalE evalBin evalArgs bind heap locals localsInit nth]in Body.
   destruct(eqb budget(W 0))eqn:Zero;cbn[bind heap locals localsInit nth]in Body;[discriminate|].
   pose proof(nonzero_budget budget Zero)as Positive.
   destruct(invoke p(exec p fuel)"e_view"[h](State(heap s)(localsInit[budget;h])))as[[values after]|error]eqn:ViewCall;
    cbn[bind heap locals localsInit nth]in Body;[|discriminate].
   destruct(expr_view_meaning p fuel names levels lists graph(State(heap s)(localsInit[budget;h]))h value values after ViewLookup Observed Meaning ViewCall)
    as[After[a[b[c[Values Payload]]]]].
   subst after values;cbn[setLocs setLoc locals heap Nat.eqb hd tl localsInit nth]in Body.
   destruct value;cbn[sourceTag SourcePayload]in Body,Payload;
    try(change(eqb(W 0)(W 6))with false in Body);try(change(eqb(W 1)(W 6))with false in Body);
    try(change(eqb(W 2)(W 6))with false in Body);try(change(eqb(W 3)(W 6))with false in Body);
    try(change(eqb(W 4)(W 6))with false in Body);try(change(eqb(W 5)(W 6))with false in Body);
    try(change(eqb(W 7)(W 6))with false in Body);try(change(eqb(W 8)(W 6))with false in Body);
    try(change(eqb(W 9)(W 6))with false in Body);cbn[bind]in Body.
   all:try(injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned;
    split;[destruct s;reflexivity|exists h;split;[exact Returned|split;[exact Meaning|exact Positive]]]).
   rewrite X64Words.eqb_refl in Body;cbn[bind]in Body.
   match type of Body with context[invoke ?program ?continuation "pi_result_d" ?args ?state]=>
    destruct(invoke program continuation "pi_result_d" args state)as[[values after]|error]eqn:Call
   end;cbn[bind heap locals localsInit nth]in Body;[|discriminate].
   destruct(IH names levels lists graph(setLocs(State(heap s)(localsInit[budget;h]))[2%nat;3%nat;4%nat;5%nat][W 6;a;b;c])
    (sub budget(W 1))b value2 values after Observed(proj2 Payload)Call)as[After[result[Values[Result Bound]]]].
   subst after values;cbn[setLocs setLoc locals heap Nat.eqb hd tl localsInit nth]in Body.
   injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned.
   split;[destruct s;reflexivity|exists result;split;[exact Returned|split;[exact Result|]]].
   cbn[ExportC.indPiTeleLen];rewrite Nat2Z.inj_succ;rewrite budget_previous in Bound by exact Positive;lia.
Qed.
End AguaLInductivePiResult.
Print Assumptions AguaLInductivePiResult.pi_result.
