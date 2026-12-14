(** F7 source candidate: both actual pn_put entry branches. Fresh-path
    execution is observed, never supplied. This control theorem makes no
    memo semantics, growth success or write-frame assertion. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
 AguaLArenaMemoPutCode AguaLArenaMemoGrowCode AguaLArenaNamePromotionMemoCodec
 AguaLArenaNamePromotionMemoCalls AguaCheckerSourcePart040.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
 AguaLArenaMemoPutCode AguaLArenaMemoGrowCode AguaLArenaNamePromotionMemoCodec
 AguaLArenaNamePromotionMemoCalls.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNamePromotionPutTrace.
Local Opaque U W add sub mul eqb ld64 invoke.

Definition pnPutValueTail := Seq
 (St64 146(Binary BAdd(Binary BMul(Var 4)(Const(W 4)))(Const(W 3)))(Var 2))
 (Return[Const(W 0)]).
Definition pnPutFreshBody := memoPutFresh namePromotionMemoSchema(memoGrowBlock namePromotionMemoSchema).
Definition PNPutPath p fuel state key value found slot values final : Prop :=
 exists rest signal last,
 fuel=Datatypes.S rest /\ values=retVal signal /\
 final=State(heap last)(locals state) /\
 let entered:=State(heap state)(localsInit[key;W 0;value;found;slot])in
 ((eqb found(W 0)=true /\ exists freshSignal fresh,
   step p(exec p rest)pnPutFreshBody entered=Ok(freshSignal,fresh) /\
   ((freshSignal=Normal /\ step p(exec p rest)pnPutValueTail fresh=Ok(signal,last)) \/
    (freshSignal<>Normal /\ signal=freshSignal /\ last=fresh))) \/
  (eqb found(W 0)=false /\ step p(exec p rest)pnPutValueTail entered=Ok(signal,last))).

Theorem pn_put_finite_decomposition p fuel state key value found slot values final :
 lookup p "pn_put"=Some AguaCheckerSourceFn1311 ->
 invoke p(exec p fuel)"pn_put"[key;W 0;value;found;slot]state=Ok(values,final) ->
 locals final=locals state /\ PNPutPath p fuel state key value found slot values final.
Proof.
 intros Lookup Run;split;[eapply invoke_locals;exact Run|].
 rewrite <-pn_put_literal in Lookup.
 destruct(@invoke_body p(exec p fuel)"pn_put"
  (exactMemoPut namePromotionMemoSchema(memoGrowBlock namePromotionMemoSchema))
  [key;W 0;value;found;slot]state values final Lookup Run)
  as[signal[last[Body[Values Final]]]].
 destruct fuel as[|rest];[discriminate Body|].
 change(step p(exec p rest)
  (Seq(Ite(Compare Eq(Var 3)(Const(W 0)))pnPutFreshBody Skip)pnPutValueTail)
  (State(heap state)(localsInit[key;W 0;value;found;slot]))=Ok(signal,last))in Body.
 exists rest,signal,last;split;[reflexivity|split;[exact Values|split;[exact Final|]]];cbn zeta.
 change(bind
  (if eqb found(W 0)then
   step p(exec p rest)pnPutFreshBody(State(heap state)(localsInit[key;W 0;value;found;slot]))
   else Ok(Normal,State(heap state)(localsInit[key;W 0;value;found;slot])))
  (fun out=>let '(r,t):=out in match r with
   |Normal=>step p(exec p rest)pnPutValueTail t|_=>Ok(r,t)end)=Ok(signal,last))in Body.
 destruct(eqb found(W 0))eqn:Found;cbn[bind]in Body.
 - left;split;[reflexivity|].
   destruct(step p(exec p rest)pnPutFreshBody(State(heap state)(localsInit[key;W 0;value;found;slot])))
    as[[freshSignal fresh]|error]eqn:Fresh;cbn[bind]in Body;[|discriminate].
   exists freshSignal,fresh;split;[reflexivity|].
   destruct freshSignal as[| |returned].
   + left;split;[reflexivity|exact Body].
   + right;injection Body as Signal State;subst signal last;split;[discriminate|split;reflexivity].
   + right;injection Body as Signal State;subst signal last;split;[discriminate|split;reflexivity].
 - right;split;[reflexivity|exact Body].
Qed.

End AguaLArenaNamePromotionPutTrace.
Print Assumptions AguaLArenaNamePromotionPutTrace.pn_put_finite_decomposition.
