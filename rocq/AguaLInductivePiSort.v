(** Actual pi_sort_tele_len returns the source optional sort telescope
    length. Accepted recursion bounds the traversal and successful count. *)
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
Module AguaLInductivePiSort.
Definition piSortBody:=
 Seq(Ite(Compare Eq(Var 0)(Const(W 0)))(Stop(Const(W 0)))Skip)
 (Seq(Call[2%nat;3%nat;4%nat;5%nat]"e_view"[Var 1])
 (Seq(Ite(Compare Eq(Var 2)(Const(W 6)))
 (Seq(Call[6%nat;7%nat]"pi_sort_tele_len"[Binary BSub(Var 0)(Const(W 1));Var 4])
 (Seq(Ite(Compare Eq(Var 6)(Const(W 0)))(Return[Const(W 0);Const(W 0)])Skip)
 (Return[Const(W 1);Binary BAdd(Var 7)(Const(W 1))])))Skip)
 (Seq(Ite(Compare Eq(Var 2)(Const(W 2)))(Return[Const(W 1);Const(W 0)])Skip)(Return[Const(W 0);Const(W 0)])))).
Definition exactPiSort:=FunDecl 2 8 piSortBody.
Definition sortTeleReply answer:=match answer with None=>[W 0;W 0]|Some count=>[W 1;W(Z.of_nat count)]end.
Lemma source_sort_depth value count:ExportC.piSortTeleLen value=Some count->count=ExportC.indPiTeleLen value.
Proof.
 revert count;induction value;intros count Read;cbn[ExportC.piSortTeleLen ExportC.indPiTeleLen]in *;try discriminate;
 try(injection Read as <-;reflexivity).
 destruct(ExportC.piSortTeleLen value2)as[depth|]eqn:Child;cbn[option_map]in Read;[|discriminate].
 injection Read as <-;f_equal;apply IHvalue2;reflexivity.
Qed.
Local Opaque U W add sub eqb exec invoke.
Theorem pi_sort p fuel:
 lookup p "e_view"=Some(exactExprView arenaTagTable)->lookup p "pi_sort_tele_len"=Some exactPiSort->
 forall names levels lists graph s budget h value returned final,
 ExprObserved graph(heap s)->FrontExprMeaning names levels lists graph h value->
 invoke p(exec p fuel)"pi_sort_tele_len"[budget;h]s=Ok(returned,final)->
 final=s/\returned=sortTeleReply(ExportC.piSortTeleLen value)/\Z.of_nat(ExportC.indPiTeleLen value)<U budget.
Proof.
 intros ViewLookup Lookup;induction fuel as[|fuel IH];intros names levels lists graph s budget h value returned final Observed Meaning Run.
 - exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run).
 - apply invoke_body with(fd:=exactPiSort)in Run;[|exact Lookup].
   destruct Run as[signal[last[Body[Returned Final]]]].
   change(step p(exec p fuel)piSortBody(State(heap s)(localsInit[budget;h]))=Ok(signal,last))in Body.
   unfold piSortBody in Body;cbn[step evalC evalCmp evalE evalBin evalArgs bind heap locals localsInit nth]in Body.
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
    try(change(eqb(W 9)(W 6))with false in Body);cbn[bind]in Body;
    try(change(eqb(W 0)(W 2))with false in Body);try(change(eqb(W 1)(W 2))with false in Body);
    try(change(eqb(W 2)(W 2))with true in Body);try(change(eqb(W 3)(W 2))with false in Body);
    try(change(eqb(W 4)(W 2))with false in Body);try(change(eqb(W 5)(W 2))with false in Body);
    try(change(eqb(W 7)(W 2))with false in Body);try(change(eqb(W 8)(W 2))with false in Body);
    try(change(eqb(W 9)(W 2))with false in Body);cbn[bind]in Body.
   all:try(injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned;
    split;[destruct s;reflexivity|split;[exact Returned|exact Positive]]).
   rewrite X64Words.eqb_refl in Body;cbn[bind]in Body.
   match type of Body with context[invoke ?program ?continuation "pi_sort_tele_len" ?args ?state]=>
    destruct(invoke program continuation "pi_sort_tele_len" args state)as[[values after]|error]eqn:Call
   end;cbn[bind heap locals localsInit nth]in Body;[|discriminate].
   destruct(IH names levels lists graph(setLocs(State(heap s)(localsInit[budget;h]))[2%nat;3%nat;4%nat;5%nat][W 6;a;b;c])
    (sub budget(W 1))b value2 values after Observed(proj2 Payload)Call)as[After[Values Bound]].
   assert(Depth:Z.of_nat(ExportC.indPiTeleLen(Syntax.EForall value1 value2))<U budget).
   { cbn[ExportC.indPiTeleLen];rewrite Nat2Z.inj_succ;rewrite budget_previous in Bound by exact Positive;lia. }
   subst after values;destruct(ExportC.piSortTeleLen value2)as[count|]eqn:Source;
    cbn[sortTeleReply setLocs setLoc locals heap Nat.eqb hd tl localsInit nth]in Body.
   + change(eqb(W 1)(W 0))with false in Body;cbn[bind]in Body.
     injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned.
     split;[destruct s;reflexivity|split;[|exact Depth]].
     cbn[ExportC.piSortTeleLen];rewrite Source;cbn[option_map sortTeleReply];rewrite <-successor_word;exact Returned.
   + rewrite X64Words.eqb_refl in Body;cbn[bind]in Body.
     injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned.
     split;[destruct s;reflexivity|split;[|exact Depth]].
     cbn[ExportC.piSortTeleLen];rewrite Source;exact Returned.
Qed.
End AguaLInductivePiSort.
Print Assumptions AguaLInductivePiSort.pi_sort.
