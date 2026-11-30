(** The original constructor telescope loop follows actual expression views.
    Successful recursion bounds source depth by the runtime budget, so both
    decrement and returned increment are exact without a supplied depth bound. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ExportC X64Words X64CompilerBin AguaL AguaLStage
 AguaLArenaHandleTagTable AguaLArenaExprObservation AguaLArenaExprMeaningExtension
 AguaLFirstCallAccepted AguaLExprViewCode AguaLExprViewMeaning.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
 AguaLArenaHandleTagTable AguaLArenaExprObservation AguaLArenaExprMeaningExtension
 AguaLFirstCallAccepted AguaLExprViewCode AguaLExprViewMeaning.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInductiveTelescope.
Definition inductiveTelescopeBody:=
 Seq(Ite(Compare Eq(Var 0)(Const(W 0)))(Stop(Const(W 0)))Skip)
 (Seq(Call[2%nat;3%nat;4%nat;5%nat]"e_view"[Var 1])
 (Seq(Ite(Compare Eq(Var 2)(Const(W 6)))
 (Seq(Call[6%nat]"ind_pi_tele_len"[Binary BSub(Var 0)(Const(W 1));Var 4])
 (Return[Binary BAdd(Var 6)(Const(W 1))]))Skip)(Return[Const(W 0)]))).
Definition exactInductiveTelescope:=FunDecl 2 7 inductiveTelescopeBody.
Lemma successor_word n:add(W(Z.of_nat n))(W 1)=W(Z.of_nat(Datatypes.S n)).
Proof. unfold add;rewrite U_W;change(U(W 1))with 1;rewrite W_add_mod,Nat2Z.inj_succ;f_equal;lia. Qed.
Local Opaque U W add sub eqb exec invoke.
Lemma nonzero_budget budget:eqb budget(W 0)=false->0<U budget.
Proof. intro Nonzero;apply eqb_false in Nonzero;pose proof(U_range budget);assert(U budget<>0)by(intro Z;apply Nonzero;apply U_injective;rewrite Z;reflexivity);lia. Qed.
Lemma budget_previous budget:0<U budget->U(sub budget(W 1))=U budget-1.
Proof. intro Positive;rewrite sub_unsigned;change(U(W 1))with 1;apply Z.mod_small;pose proof(U_range budget);lia. Qed.
Theorem inductive_telescope p fuel:
 lookup p "e_view"=Some(exactExprView arenaTagTable)->
 lookup p "ind_pi_tele_len"=Some exactInductiveTelescope->
 forall names levels lists graph s budget h value returned final,
 ExprObserved graph(heap s)->FrontExprMeaning names levels lists graph h value->
 invoke p(exec p fuel)"ind_pi_tele_len"[budget;h]s=Ok(returned,final)->
 final=s/\returned=[W(Z.of_nat(ExportC.indPiTeleLen value))]/\Z.of_nat(ExportC.indPiTeleLen value)<U budget.
Proof.
 intros ViewLookup Lookup;induction fuel as[|fuel IH];intros names levels lists graph s budget h value returned final Observed Meaning Run.
 - exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run).
 - apply invoke_body with(fd:=exactInductiveTelescope)in Run;[|exact Lookup].
   destruct Run as[signal[last[Body[Returned Final]]]].
   change(step p(exec p fuel)inductiveTelescopeBody(State(heap s)(localsInit[budget;h]))=Ok(signal,last))in Body.
   unfold inductiveTelescopeBody in Body;cbn[step evalC evalCmp evalE evalBin evalArgs bind heap locals localsInit nth]in Body.
   destruct(eqb budget(W 0))eqn:Zero;cbn[bind heap locals localsInit nth]in Body;[discriminate|].
   pose proof(nonzero_budget budget Zero)as Positive.
   destruct(invoke p(exec p fuel)"e_view"[h](State(heap s)(localsInit[budget;h])))as[[values after]|error]eqn:ViewCall;
     cbn[bind heap locals localsInit nth]in Body;[|discriminate].
   destruct(expr_view_meaning p fuel names levels lists graph (State(heap s)(localsInit[budget;h])) h value values after ViewLookup Observed Meaning ViewCall)
     as[After[a[b[c[Values Payload]]]]].
   subst after values;cbn[setLocs setLoc locals heap Nat.eqb hd tl localsInit nth]in Body.
   destruct value;cbn[sourceTag SourcePayload]in Body,Payload;
     try(change(eqb(W 0)(W 6))with false in Body);
     try(change(eqb(W 1)(W 6))with false in Body);
     try(change(eqb(W 2)(W 6))with false in Body);
     try(change(eqb(W 3)(W 6))with false in Body);
     try(change(eqb(W 4)(W 6))with false in Body);
     try(change(eqb(W 5)(W 6))with false in Body);
     try(change(eqb(W 7)(W 6))with false in Body);
     try(change(eqb(W 8)(W 6))with false in Body);
     try(change(eqb(W 9)(W 6))with false in Body);
     cbn[bind]in Body.
   all:try(injection Body as Signal State;subst signal last final;cbn[retVal]in Returned;split;[destruct s;reflexivity|split;[exact Returned|exact Positive]]).
   rewrite X64Words.eqb_refl in Body;cbn[bind]in Body.
   match type of Body with context[invoke ?program ?continuation "ind_pi_tele_len" ?args ?state]=>
    destruct(invoke program continuation "ind_pi_tele_len" args state)as[[values after]|error]eqn:Call
   end;cbn[bind heap locals localsInit nth]in Body;[|discriminate].
   destruct(IH names levels lists graph (setLocs(State(heap s)(localsInit[budget;h]))[2%nat;3%nat;4%nat;5%nat][W 6;a;b;c]) (sub budget(W 1)) b value2 values after Observed(proj2 Payload)Call)
     as[After[Values Bound]].
   subst after values;cbn[setLocs setLoc locals heap Nat.eqb hd tl localsInit nth]in Body.
   injection Body as Signal State;subst signal last final;cbn[retVal]in Returned.
   split;[destruct s;reflexivity|split].
   + cbn[ExportC.indPiTeleLen];rewrite <-successor_word;exact Returned.
   + cbn[ExportC.indPiTeleLen];rewrite Nat2Z.inj_succ;rewrite budget_previous in Bound by exact Positive;lia.
Qed.
End AguaLInductiveTelescope.
Print Assumptions AguaLInductiveTelescope.inductive_telescope.
