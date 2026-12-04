(** F7 source candidate: checked reader events and the three pn_arm paths.
    Parent invocations are derived finite events, not semantic premises.
    Saved payloads are read before recursion; the arm never decrements f. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
 AguaLArenaNamePromotionReaderExpr AguaLArenaNamePromotionControl AguaCheckerSourcePart040.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
 AguaLArenaNamePromotionReaderExpr AguaLArenaNamePromotionControl.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNamePromotionArmTrace.
Local Opaque U W add sub mul eqb ld64 invoke.

Definition PNAnonPath p fuel s value final : Prop :=
 evalC(pnCountGuard(W 34))s=Ok false /\
 exists returned middle,
 PNCall p fuel "pi_nanon"[][8]s returned middle(setLocs middle[8]returned) /\
 value=locals(setLocs middle[8]returned)8 /\ final=setLocs middle[8]returned.

Definition PNStringPath p fuel s value final : Prop :=
 evalC(pnCountGuard(W 36))s=Ok false /\
 exists parent offset length childValues childMiddle internValues internMiddle,
 evalE pnArmStringParent s=Ok parent /\
 evalE pnArmStringOffset(setLoc s 5 parent)=Ok offset /\
 evalE pnArmStringLength(setLoc(setLoc s 5 parent)6 offset)=Ok length /\
 let saved:=setLoc(setLoc(setLoc s 5 parent)6 offset)7 length in
 let promoted:=setLocs childMiddle[5]childValues in
 let interned:=setLocs internMiddle[8]internValues in
 PNCall p fuel "promote_n"[locals saved 0;locals saved 5][5]saved childValues childMiddle promoted /\
 PNCall p fuel "pi_nstr"[locals promoted 5;locals promoted 6;locals promoted 7]
  [8]promoted internValues internMiddle interned /\
 value=locals interned 8 /\ final=interned.

Definition PNNumberPath p fuel s value final : Prop :=
 evalC(pnCountGuard(W 38))s=Ok false /\
 exists parent number childValues childMiddle internValues internMiddle,
 evalE pnArmNumberParent s=Ok parent /\
 evalE pnArmNumberValue(setLoc s 5 parent)=Ok number /\
 let saved:=setLoc(setLoc s 5 parent)6 number in
 let promoted:=setLocs childMiddle[5]childValues in
 let interned:=setLocs internMiddle[8]internValues in
 PNCall p fuel "promote_n"[locals saved 0;locals saved 5][5]saved childValues childMiddle promoted /\
 PNCall p fuel "pi_nnum"[locals promoted 5;locals promoted 6]
  [8]promoted internValues internMiddle interned /\
 value=locals interned 8 /\ final=interned.

Definition PNArmPath p fuel s value final : Prop :=
 exists tag tier index,
 evalE pnArmTagRead s=Ok tag /\
 evalE pnArmTierRead(setLoc s 2 tag)=Ok tier /\
 evalE pnArmIndexRead(setLoc(setLoc s 2 tag)3 tier)=Ok index /\
 let ready:=setLoc(setLoc(setLoc s 2 tag)3 tier)4 index in
 evalC pnArmWidthGuard ready=Ok false /\
 evalC pnArmClosedGuard ready=Ok false /\
 ((eqb tag(W 0)=true /\ PNAnonPath p fuel ready value final) \/
  (eqb tag(W 0)=false /\ eqb tag(W 1)=true /\ PNStringPath p fuel ready value final) \/
  (eqb tag(W 0)=false /\ eqb tag(W 1)=false /\ eqb tag(W 2)=true /\ PNNumberPath p fuel ready value final)).

Theorem pn_anon_body_step p fuel s signal final :
 step p(exec p fuel)pnAnonBody s=Ok(signal,final) ->
 exists value,signal=Returned[value] /\ PNAnonPath p fuel s value final.
Proof.
 unfold pnAnonBody,pnAbortGuard;cbn[step bind].
 destruct(evalC(pnCountGuard(W 34))s)as[inside|error]eqn:Count;cbn[bind];[|discriminate].
 destruct inside;cbn[step evalE evalArgs bind];[discriminate|].
 destruct(invoke p(exec p fuel)"pi_nanon"[]s)as[[returned middle]|error]eqn:Call;
 cbn[bind];[|discriminate].
 intro Run;injection Run as Signal State;subst signal final.
 exists(locals(setLocs middle[8]returned)8);split;[reflexivity|split;[exact Count|]].
 exists returned,middle;split;[apply pn_call_observation;exact Call|split;reflexivity].
Qed.

Theorem pn_string_body_step p fuel s signal final :
 step p(exec p fuel)pnStringBody s=Ok(signal,final) ->
 exists value,signal=Returned[value] /\ PNStringPath p fuel s value final.
Proof.
 unfold pnStringBody,pnAbortGuard;cbn[step bind].
 destruct(evalC(pnCountGuard(W 36))s)as[inside|error]eqn:Count;cbn[bind];[|discriminate].
 destruct inside;cbn[step bind];[cbn[evalE bind];discriminate|].
 destruct(evalE pnArmStringParent s)as[parent|error]eqn:Parent;cbn[bind];[|discriminate].
 destruct(evalE pnArmStringOffset(setLoc s 5 parent))as[offset|error]eqn:Offset;cbn[bind];[|discriminate].
 destruct(evalE pnArmStringLength(setLoc(setLoc s 5 parent)6 offset))as[length|error]eqn:Length;
 cbn[bind];[|discriminate].
 set(saved:=setLoc(setLoc(setLoc s 5 parent)6 offset)7 length).
 cbn[evalArgs evalE bind].
 destruct(invoke p(exec p fuel)"promote_n"[locals saved 0;locals saved 5]saved)
  as[[childValues childMiddle]|error]eqn:Child;cbn[bind];[|discriminate].
 set(promoted:=setLocs childMiddle[5]childValues).
 destruct(invoke p(exec p fuel)"pi_nstr"[locals promoted 5;locals promoted 6;locals promoted 7]promoted)
  as[[internValues internMiddle]|error]eqn:Intern;cbn[bind];[|discriminate].
 intro Run;injection Run as Signal State;subst signal final.
 exists(locals(setLocs internMiddle[8]internValues)8);split;[reflexivity|split;[exact Count|]].
 exists parent,offset,length,childValues,childMiddle,internValues,internMiddle.
 split;[exact Parent|split;[exact Offset|split;[exact Length|]]];cbn zeta.
 split;[apply pn_call_observation;exact Child|].
 split;[apply pn_call_observation;exact Intern|split;reflexivity].
Qed.

Theorem pn_number_body_step p fuel s signal final :
 step p(exec p fuel)pnNumberBody s=Ok(signal,final) ->
 exists value,signal=Returned[value] /\ PNNumberPath p fuel s value final.
Proof.
 unfold pnNumberBody,pnAbortGuard;cbn[step bind].
 destruct(evalC(pnCountGuard(W 38))s)as[inside|error]eqn:Count;cbn[bind];[|discriminate].
 destruct inside;cbn[step bind];[cbn[evalE bind];discriminate|].
 destruct(evalE pnArmNumberParent s)as[parent|error]eqn:Parent;cbn[bind];[|discriminate].
 destruct(evalE pnArmNumberValue(setLoc s 5 parent))as[number|error]eqn:Number;cbn[bind];[|discriminate].
 set(saved:=setLoc(setLoc s 5 parent)6 number).
 cbn[evalArgs evalE bind].
 destruct(invoke p(exec p fuel)"promote_n"[locals saved 0;locals saved 5]saved)
  as[[childValues childMiddle]|error]eqn:Child;cbn[bind];[|discriminate].
 set(promoted:=setLocs childMiddle[5]childValues).
 destruct(invoke p(exec p fuel)"pi_nnum"[locals promoted 5;locals promoted 6]promoted)
  as[[internValues internMiddle]|error]eqn:Intern;cbn[bind];[|discriminate].
 intro Run;injection Run as Signal State;subst signal final.
 exists(locals(setLocs internMiddle[8]internValues)8);split;[reflexivity|split;[exact Count|]].
 exists parent,number,childValues,childMiddle,internValues,internMiddle.
 split;[exact Parent|split;[exact Number|]];cbn zeta.
 split;[apply pn_call_observation;exact Child|].
 split;[apply pn_call_observation;exact Intern|split;reflexivity].
Qed.

Local Opaque pnAnonBody pnStringBody pnNumberBody.
Theorem pn_arm_body_step p fuel s signal final :
 step p(exec p fuel)pnArmBody s=Ok(signal,final) ->
 exists value,signal=Returned[value] /\ PNArmPath p fuel s value final.
Proof.
 unfold pnArmBody,pnAbortGuard;cbn[step bind].
 destruct(evalE pnArmTagRead s)as[tag|error]eqn:Tag;cbn[bind];[|discriminate].
 destruct(evalE pnArmTierRead(setLoc s 2 tag))as[tier|error]eqn:Tier;cbn[bind];[|discriminate].
 destruct(evalE pnArmIndexRead(setLoc(setLoc s 2 tag)3 tier))as[index|error]eqn:Index;
 cbn[bind];[|discriminate].
 set(ready:=setLoc(setLoc(setLoc s 2 tag)3 tier)4 index).
 destruct(evalC pnArmWidthGuard ready)as[wide|error]eqn:Width;cbn[bind];[|discriminate].
 destruct wide;cbn[step bind];[cbn[evalE bind];discriminate|].
 destruct(evalC pnArmClosedGuard ready)as[closed|error]eqn:Closed;cbn[bind];[|discriminate].
 destruct closed;cbn[step bind];[cbn[evalE bind];discriminate|].
 change((if eqb tag(W 0) then
  bind(step p(exec p fuel)pnAnonBody ready)(fun out=>let '(r,t):=out in
   match r with Normal=>step p(exec p fuel)
    (Seq(Ite(Compare Eq(Var 2)(Const(W 1)))pnStringBody Skip)
     (Seq(Ite(Compare Eq(Var 2)(Const(W 2)))pnNumberBody Skip)(Stop(Const(W 0)))))t
   |_=>Ok(r,t)end)
  else step p(exec p fuel)
   (Seq(Ite(Compare Eq(Var 2)(Const(W 1)))pnStringBody Skip)
    (Seq(Ite(Compare Eq(Var 2)(Const(W 2)))pnNumberBody Skip)(Stop(Const(W 0)))))ready)
  =Ok(signal,final) -> _).
 destruct(eqb tag(W 0))eqn:Anon.
 - destruct(step p(exec p fuel)pnAnonBody ready)as[[r t]|error]eqn:Run;cbn[bind];[|discriminate].
   destruct(pn_anon_body_step p fuel ready r t Run)as[value[Signal Path]];subst r.
   intro End;injection End as Signal State;subst signal final.
   exists value;split;[reflexivity|exists tag,tier,index].
   split;[exact Tag|split;[exact Tier|split;[exact Index|]]];cbn zeta.
   split;[exact Width|split;[exact Closed|left;split;assumption]].
 - cbn[step evalC evalE evalCmp bind];change((if eqb tag(W 1) then _ else _)=_ -> _).
   destruct(eqb tag(W 1))eqn:Str.
   + destruct(step p(exec p fuel)pnStringBody ready)as[[r t]|error]eqn:Run;cbn[bind];[|discriminate].
     destruct(pn_string_body_step p fuel ready r t Run)as[value[Signal Path]];subst r.
     intro End;injection End as Signal State;subst signal final.
     exists value;split;[reflexivity|exists tag,tier,index].
     split;[exact Tag|split;[exact Tier|split;[exact Index|]]];cbn zeta.
     split;[exact Width|split;[exact Closed|right;left;repeat split;assumption]].
   + cbn[step evalC evalE evalCmp bind];change((if eqb tag(W 2) then _ else _)=_ -> _).
     destruct(eqb tag(W 2))eqn:Num;[|cbn[step evalE bind];discriminate].
     destruct(step p(exec p fuel)pnNumberBody ready)as[[r t]|error]eqn:Run;cbn[bind];[|discriminate].
     destruct(pn_number_body_step p fuel ready r t Run)as[value[Signal Path]];subst r.
     intro End;injection End as Signal State;subst signal final.
     exists value;split;[reflexivity|exists tag,tier,index].
     split;[exact Tag|split;[exact Tier|split;[exact Index|]]];cbn zeta.
     split;[exact Width|split;[exact Closed|right;right;repeat split;assumption]].
Qed.

Theorem pn_arm_finite_decomposition p fuel state f h values final :
 lookup p "pn_arm"=Some AguaCheckerSourceFn1307 ->
 invoke p(exec p fuel)"pn_arm"[f;h]state=Ok(values,final) ->
 locals final=locals state /\ exists rest value last,
 fuel=Datatypes.S rest /\ values=[value] /\ final=State(heap last)(locals state) /\
 PNArmPath p rest(State(heap state)(localsInit[f;h]))value last.
Proof.
 intros Lookup Run;split;[eapply invoke_locals;exact Run|].
 rewrite <-pn_arm_full_literal in Lookup.
 destruct(@invoke_body p(exec p fuel)"pn_arm"exactPnArm[f;h]state values final Lookup Run)
  as[signal[last[Body[Values Final]]]].
 destruct fuel as[|rest];[discriminate Body|].
 change(step p(exec p rest)pnArmBody(State(heap state)(localsInit[f;h]))=Ok(signal,last))in Body.
 destruct(pn_arm_body_step p rest(State(heap state)(localsInit[f;h]))signal last Body)
  as[value[Signal Path]].
 subst signal;cbn[retVal]in Values.
 exists rest,value,last;split;[reflexivity|split;[exact Values|split;assumption]].
Qed.

End AguaLArenaNamePromotionArmTrace.
Print Assumptions AguaLArenaNamePromotionArmTrace.pn_anon_body_step.
Print Assumptions AguaLArenaNamePromotionArmTrace.pn_string_body_step.
Print Assumptions AguaLArenaNamePromotionArmTrace.pn_number_body_step.
Print Assumptions AguaLArenaNamePromotionArmTrace.pn_arm_body_step.
Print Assumptions AguaLArenaNamePromotionArmTrace.pn_arm_finite_decomposition.
