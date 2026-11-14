(** The actual sub_val binder-info branch, through the emitted bounded
    word matcher. Both success and rejection preserve the caller state. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLFrontMatchCode
 AguaLFrontBinderCode AguaLFrontBinderExecution AguaLFrontSubValCode.
Import ListNotations X64Words AguaL AguaLStage AguaLFrontMatchCode
 AguaLFrontBinderCode AguaLFrontBinderExecution AguaLFrontSubValCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubValBinder.
Local Opaque word byte U W eqb.
Theorem sub_val_binder_body p fuel binderName boolName listName stringName slotName matchName s q t :
 lookup p binderName=Some(exactBinder matchName) ->
 lookup p matchName=Some(exactMatch wordLiteralBytes) ->
 locals s 1%nat=W 5 ->
 step p(exec p fuel)(subValBody binderName boolName listName stringName slotName)s=Ok(q,t) ->
 q=Returned[binderValue(heap s)(locals s 2%nat)] /\ heap t=heap s.
Proof.
 intros Binder Match Key Run;unfold subValBody in Run;
 cbn[step evalC evalE evalCmp bind]in Run;rewrite Key,eqb_refl in Run;
 cbn[step evalArgs evalE bind]in Run.
 destruct(invoke p(exec p fuel)binderName[locals s 2%nat]s)as[[values after]|error]eqn:Call;
 cbn[bind]in Run;[|discriminate].
 destruct(binder_invoke p fuel binderName matchName s(locals s 2%nat)values after Binder Match Call)as[Values Same].
 subst values after;cbn[step evalArgs evalE bind setLocs setLoc locals Nat.eqb hd tl]in Run.
 inversion Run;subst;split;reflexivity.
Qed.
Theorem sub_val_binder_invoke p fuel name binderName boolName listName stringName slotName matchName s position value values final :
 lookup p name=Some(exactSubVal binderName boolName listName stringName slotName) ->
 lookup p binderName=Some(exactBinder matchName) ->
 lookup p matchName=Some(exactMatch wordLiteralBytes) ->
 invoke p(exec p fuel)name[position;W 5;value]s=Ok(values,final) ->
 values=[binderValue(heap s)value] /\ final=s.
Proof.
 intros Lookup Binder Match Run;
 apply invoke_body with(fd:=exactSubVal binderName boolName listName stringName slotName)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Values Final]]]];destruct fuel;[discriminate|].
 change(step p(exec p fuel)(subValBody binderName boolName listName stringName slotName)
 (State(heap s)(localsInit[position;W 5;value]))=Ok(signal,last))in Body.
 destruct(sub_val_binder_body p fuel binderName boolName listName stringName slotName matchName
 (State(heap s)(localsInit[position;W 5;value]))signal last Binder Match eq_refl Body)as[Signal Memory].
 subst signal;cbn[retVal]in Values;subst values final;split;[reflexivity|].
 rewrite Memory;destruct s;reflexivity.
Qed.
End AguaLFrontSubValBinder.
Print Assumptions AguaLFrontSubValBinder.sub_val_binder_invoke.
