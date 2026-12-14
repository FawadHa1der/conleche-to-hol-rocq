(** F7 source candidate: the successful literal promote_n path, including
    the fresh second probe. All nested invocations below are conclusions.
    No memo representation or recursive semantic callback is assumed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
 AguaLArenaLevelColumnCode AguaLArenaNamePromotionControl AguaLArenaNamePromotionPutTrace
 AguaCheckerSourcePart040 AguaCheckerSourcePart042.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
 AguaLArenaLevelColumnCode AguaLArenaNamePromotionControl AguaLArenaNamePromotionPutTrace.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNamePromotionOuterTrace.
Local Opaque U W add sub mul eqb ld64 invoke.

Definition PNOuterMiss p fuel s value final : Prop :=
 exists armValues armMiddle probeValues probeMiddle putValues putMiddle,
 let armed:=setLocs armMiddle[5%nat]armValues in
 let probed:=setLocs probeMiddle[2%nat;3%nat;4%nat]probeValues in
 let put:=setLocs putMiddle[6%nat]putValues in
 PNCall p fuel "pn_arm"[sub(locals s 0)(W 1);locals s 1][5%nat]s armValues armMiddle armed /\
 PNCall p fuel "pn_find"[locals armed 1;W 0][2%nat;3%nat;4%nat]armed probeValues probeMiddle probed /\
 PNCall p fuel "pn_put"[locals probed 1;W 0;locals probed 5;locals probed 2;locals probed 3]
  [6%nat]probed putValues putMiddle put /\
 PNPutPath p fuel probed(locals probed 1)(locals probed 5)(locals probed 2)(locals probed 3)
  putValues putMiddle /\
 value=locals put 5 /\ final=put.

Definition PNOuterPath p fuel s value final : Prop :=
 eqb(locals s 0)(W 0)=false /\
 ((eqb(handleTierWord(locals s 1))(W 0)=true /\ value=locals s 1 /\ final=s) \/
  (eqb(handleTierWord(locals s 1))(W 0)=false /\
   exists foundValues foundMiddle,
   let found:=setLocs foundMiddle[2%nat;3%nat;4%nat]foundValues in
   PNCall p fuel "pn_find"[locals s 1;W 0][2%nat;3%nat;4%nat]s foundValues foundMiddle found /\
   ((eqb(locals found 2)(W 0)=false /\ evalE pnMemoValueExpr found=Ok value /\ final=found) \/
    (eqb(locals found 2)(W 0)=true /\ PNOuterMiss p fuel found value final)))).

Theorem pn_outer_miss_step p fuel s signal final :
 lookup p "pn_put"=Some AguaCheckerSourceFn1311 ->
 step p(exec p fuel)pnOuterTail s=Ok(signal,final) ->
 exists value,signal=Returned[value] /\ PNOuterMiss p fuel s value final.
Proof.
 intro PutLookup.
 unfold pnOuterTail;cbn[step evalArgs evalE evalBin bind].
 destruct(invoke p(exec p fuel)"pn_arm"[sub(locals s 0)(W 1);locals s 1]s)
  as[[armValues armMiddle]|error]eqn:Arm;cbn[bind];[|discriminate].
 set(armed:=setLocs armMiddle[5%nat]armValues).
 destruct(invoke p(exec p fuel)"pn_find"[locals armed 1;W 0]armed)
  as[[probeValues probeMiddle]|error]eqn:Probe;cbn[bind];[|discriminate].
 set(probed:=setLocs probeMiddle[2%nat;3%nat;4%nat]probeValues).
 destruct(invoke p(exec p fuel)"pn_put"
  [locals probed 1;W 0;locals probed 5;locals probed 2;locals probed 3]probed)
  as[[putValues putMiddle]|error]eqn:Put;cbn[bind];[|discriminate].
 intro Run;injection Run as Signal State;subst signal final.
 exists(locals(setLocs putMiddle[6%nat]putValues)5);split;[reflexivity|].
 exists armValues,armMiddle,probeValues,probeMiddle,putValues,putMiddle;cbn zeta.
 split;[apply pn_call_observation;exact Arm|].
 split;[apply pn_call_observation;exact Probe|].
 split;[apply pn_call_observation;exact Put|].
 split;[exact(proj2(pn_put_finite_decomposition p fuel probed(locals probed 1)
  (locals probed 5)(locals probed 2)(locals probed 3)putValues putMiddle PutLookup Put))|split;reflexivity].
Qed.

Local Opaque pnOuterTail pnMemoValueExpr.
Theorem pn_outer_body_step p fuel s signal final :
 lookup p "pn_put"=Some AguaCheckerSourceFn1311 ->
 step p(exec p fuel)pnOuterBody s=Ok(signal,final) ->
 exists value,signal=Returned[value] /\ PNOuterPath p fuel s value final.
Proof.
 intro PutLookup.
 unfold pnOuterBody,pnAbortGuard;cbn[step evalC evalE evalCmp evalArgs bind handleTierExpr].
 destruct(eqb(locals s 0)(W 0))eqn:Fuel;cbn[step evalE bind];[discriminate|].
 cbn[step evalC evalE evalCmp evalArgs bind handleTierExpr].
 fold(handleTierWord(locals s 1)).
 destruct(eqb(handleTierWord(locals s 1))(W 0))eqn:Tier;cbn[step evalArgs evalE bind].
 - intro Run;injection Run as Signal State;subst signal final.
   exists(locals s 1);split;[reflexivity|split;[exact Fuel|left;repeat split;assumption||reflexivity]].
 - destruct(invoke p(exec p fuel)"pn_find"[locals s 1;W 0]s)
    as[[foundValues foundMiddle]|error]eqn:Find;cbn[step evalC evalE evalCmp bind];[|discriminate].
   set(found:=setLocs foundMiddle[2%nat;3%nat;4%nat]foundValues).
   destruct(eqb(locals found 2)(W 0))eqn:Hit;cbn[negb step evalArgs evalE bind].
   + intro Run;destruct(pn_outer_miss_step p fuel found signal final PutLookup Run)as[value[Signal Path]].
     exists value;split;[exact Signal|split;[exact Fuel|right;split;[exact Tier|]]].
     exists foundValues,foundMiddle;cbn zeta;split;[apply pn_call_observation;exact Find|].
     right;split;assumption.
   + destruct(evalE pnMemoValueExpr found)as[value|error]eqn:Read;cbn[bind];[|discriminate].
     intro Run;injection Run as Signal State;subst signal final.
     exists value;split;[reflexivity|split;[exact Fuel|right;split;[exact Tier|]]].
     exists foundValues,foundMiddle;cbn zeta;split;[apply pn_call_observation;exact Find|].
     left;split;[exact Hit|split;[exact Read|reflexivity]].
Qed.

(** No first probe slot appears in the put event. The put result is assigned
    only to local6; the original arm result in local5 is the outer return. *)
Theorem pn_outer_miss_saved p fuel s value final : PNOuterMiss p fuel s value final ->
 locals final 0=locals s 0 /\ locals final 1=locals s 1 /\
 exists armValues armMiddle,
 invoke p(exec p fuel)"pn_arm"[sub(locals s 0)(W 1);locals s 1]s=Ok(armValues,armMiddle) /\
 value=hd(W 0)armValues.
Proof.
 intros[armValues[armMiddle[probeValues[probeMiddle[putValues[putMiddle
  [Arm[Probe[Put[Cases[Value Final]]]]]]]]]]].
 subst final;rewrite Value.
 pose proof(pn_call_saved_local _ _ _ _ _ _ _ _ _ 0 Put ltac:(cbn;intuition discriminate))as PutFuel.
 pose proof(pn_call_saved_local _ _ _ _ _ _ _ _ _ 1 Put ltac:(cbn;intuition discriminate))as PutHandle.
 pose proof(pn_call_saved_local _ _ _ _ _ _ _ _ _ 5 Put ltac:(cbn;intuition discriminate))as PutResult.
 pose proof(pn_call_saved_local _ _ _ _ _ _ _ _ _ 0 Probe ltac:(cbn;intuition discriminate))as ProbeFuel.
 pose proof(pn_call_saved_local _ _ _ _ _ _ _ _ _ 1 Probe ltac:(cbn;intuition discriminate))as ProbeHandle.
 pose proof(pn_call_saved_local _ _ _ _ _ _ _ _ _ 5 Probe ltac:(cbn;intuition discriminate))as ProbeResult.
 pose proof(pn_call_saved_local _ _ _ _ _ _ _ _ _ 0 Arm ltac:(cbn;intuition discriminate))as ArmFuel.
 pose proof(pn_call_saved_local _ _ _ _ _ _ _ _ _ 1 Arm ltac:(cbn;intuition discriminate))as ArmHandle.
 split;[rewrite PutFuel,ProbeFuel;exact ArmFuel|].
 split;[rewrite PutHandle,ProbeHandle;exact ArmHandle|].
 exists armValues,armMiddle;split;[exact(proj1 Arm)|].
 rewrite PutResult,ProbeResult;exact(pn_call_assigned_one _ _ _ _ _ _ _ _ _ Arm).
Qed.

Theorem promote_n_finite_decomposition p fuel state f h values final :
 lookup p "promote_n"=Some AguaCheckerSourceFn1347 ->
 lookup p "pn_put"=Some AguaCheckerSourceFn1311 ->
 invoke p(exec p fuel)"promote_n"[f;h]state=Ok(values,final) ->
 locals final=locals state /\ exists rest value last,
 fuel=Datatypes.S rest /\ values=[value] /\
 final=State(heap last)(locals state) /\
 PNOuterPath p rest(State(heap state)(localsInit[f;h]))value last /\
 f<>W 0 /\ U(sub f(W 1))=U f-1 /\
 Z.to_nat(U f)=Datatypes.S(Z.to_nat(U(sub f(W 1)))).
Proof.
 intros Lookup PutLookup Run;split;[eapply invoke_locals;exact Run|].
 rewrite <-promote_n_full_literal in Lookup.
 destruct(@invoke_body p(exec p fuel)"promote_n"exactPromoteN[f;h]state values final Lookup Run)
  as[signal[last[Body[Values Final]]]].
 destruct fuel as[|rest];[discriminate Body|].
 change(step p(exec p rest)pnOuterBody(State(heap state)(localsInit[f;h]))=Ok(signal,last))in Body.
 destruct(pn_outer_body_step p rest(State(heap state)(localsInit[f;h]))signal last PutLookup Body)
  as[value[Signal Path]].
 subst signal;cbn[retVal]in Values.
 exists rest,value,last;split;[reflexivity|split;[exact Values|split;[exact Final|split;[exact Path|]]]].
 apply pn_source_predecessor;exact(proj1 Path).
Qed.

Theorem promote_n_zero_source_fuel_refused p fuel state h values final :
 lookup p "promote_n"=Some AguaCheckerSourceFn1347 ->
 invoke p(exec p fuel)"promote_n"[W 0;h]state<>Ok(values,final).
Proof.
 intros Lookup Run;rewrite <-promote_n_full_literal in Lookup.
 destruct(@invoke_body p(exec p fuel)"promote_n"exactPromoteN[W 0;h]state values final Lookup Run)
  as[signal[last[Body[Values Final]]]].
 destruct fuel as[|rest];[discriminate Body|].
 change(step p(exec p rest)pnOuterBody(State(heap state)(localsInit[W 0;h]))=Ok(signal,last))in Body.
 unfold pnOuterBody,pnAbortGuard in Body;cbn[step evalC evalE evalCmp bind localsInit locals]in Body.
 rewrite eqb_refl in Body;cbn[step evalE bind]in Body;discriminate.
Qed.

End AguaLArenaNamePromotionOuterTrace.
Print Assumptions AguaLArenaNamePromotionOuterTrace.pn_outer_miss_step.
Print Assumptions AguaLArenaNamePromotionOuterTrace.pn_outer_body_step.
Print Assumptions AguaLArenaNamePromotionOuterTrace.pn_outer_miss_saved.
Print Assumptions AguaLArenaNamePromotionOuterTrace.promote_n_finite_decomposition.
Print Assumptions AguaLArenaNamePromotionOuterTrace.promote_n_zero_source_fuel_refused.
