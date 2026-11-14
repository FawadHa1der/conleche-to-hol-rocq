(** Exact Boolean-field dispatch. A parsed false value is successful;
    only the Boolean scanner's failure flag maps to a zero endpoint. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLFrontMatchCode
 AguaLFrontMatchTotal AguaLFrontBoolCode AguaLFrontBoolExecution AguaLFrontSubValCode.
Import ListNotations X64Words AguaL AguaLStage AguaLFrontMatchCode
 AguaLFrontMatchTotal AguaLFrontBoolCode AguaLFrontBoolExecution AguaLFrontSubValCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubValBool.
Definition boolEnd m index:=
 if negb(eqb(matchValue m boolLiteralBytes index(W 0)(W 4)(W 0))(W 0))then add index(W 4)else
 if negb(eqb(matchValue m boolLiteralBytes index(W 4)(W 5)(W 0))(W 0))then add index(W 5)else W 0.
Local Opaque word byte U W eqb matchValue.
Theorem sub_val_bool_body p fuel binderName boolName listName stringName slotName matchName s q t :
 lookup p boolName=Some(exactBool matchName) ->lookup p matchName=Some(exactMatch boolLiteralBytes) ->
 locals s 1%nat=W 37 ->
 step p(exec p fuel)(subValBody binderName boolName listName stringName slotName)s=Ok(q,t) ->
 q=Returned[boolEnd(heap s)(locals s 2%nat)] /\ heap t=heap s.
Proof.
 intros Boolean Match Key Run;unfold subValBody in Run;
 cbn[step evalC evalE evalCmp bind]in Run;rewrite Key in Run.
 assert(Distinct:eqb(W 37)(W 5)=false)by reflexivity.
 rewrite Distinct in Run;cbn[step evalC evalE evalCmp bind]in Run;
 rewrite Key,eqb_refl in Run;cbn[step evalArgs evalE bind]in Run.
 destruct(invoke p(exec p fuel)boolName[locals s 2%nat]s)as[[values after]|error]eqn:Call;
 cbn[bind]in Run;[|discriminate].
 destruct(bool_invoke p fuel boolName matchName s(locals s 2%nat)values after Boolean Match Call)as[Values Same].
 subst values after;unfold boolValue in Run;unfold boolEnd.
 destruct(negb(eqb(matchValue(heap s)boolLiteralBytes(locals s 2%nat)(W 0)(W 4)(W 0))(W 0)));
 [|destruct(negb(eqb(matchValue(heap s)boolLiteralBytes(locals s 2%nat)(W 4)(W 5)(W 0))(W 0)))];
 cbn[step evalC evalCmp evalArgs evalE bind setLocs setLoc locals Nat.eqb hd tl]in Run;
 change(eqb(W 1)(W 0))with false in Run || change(eqb(W 0)(W 0))with true in Run;
 cbn[bind step evalArgs evalE setLoc locals Nat.eqb]in Run;
 inversion Run;subst;split;reflexivity.
Qed.
Theorem sub_val_bool_invoke p fuel name binderName boolName listName stringName slotName matchName s position value values final :
 lookup p name=Some(exactSubVal binderName boolName listName stringName slotName) ->
 lookup p boolName=Some(exactBool matchName) ->lookup p matchName=Some(exactMatch boolLiteralBytes) ->
 invoke p(exec p fuel)name[position;W 37;value]s=Ok(values,final) ->
 values=[boolEnd(heap s)value] /\ final=s.
Proof.
 intros Lookup Boolean Match Run;
 apply invoke_body with(fd:=exactSubVal binderName boolName listName stringName slotName)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Values Final]]]];destruct fuel;[discriminate|].
 change(step p(exec p fuel)(subValBody binderName boolName listName stringName slotName)
 (State(heap s)(localsInit[position;W 37;value]))=Ok(signal,last))in Body.
 destruct(sub_val_bool_body p fuel binderName boolName listName stringName slotName matchName
 (State(heap s)(localsInit[position;W 37;value]))signal last Boolean Match eq_refl Body)as[Signal Memory].
 subst signal;cbn[retVal]in Values;subst values final;split;[reflexivity|].
 rewrite Memory;destruct s;reflexivity.
Qed.
End AguaLFrontSubValBool.
Print Assumptions AguaLFrontSubValBool.sub_val_bool_invoke.
