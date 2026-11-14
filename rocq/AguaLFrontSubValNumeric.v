(** Actual ordinary-number branch of sub_val, through its real slot_nat,
    num_end and skip_digits callees. The four specialized branches remain
    separate obligations rather than assumed callback correctness. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontSlotNatCode AguaLFrontSlotNatExecution AguaLFrontSubValCode.
Import ListNotations X64Words AguaL AguaLStage AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontSlotNatCode AguaLFrontSlotNatExecution AguaLFrontSubValCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubValNumeric.
Local Opaque word byte U W eqb.
Theorem sub_val_numeric_body p fuel binderName boolName listName stringName slotName numName digitsName s q t :
 lookup p slotName=Some(exactSlotNat numName) ->lookup p numName=Some(exactNumEnd digitsName) ->
 lookup p digitsName=Some(exactSkip decimalClasses) ->
 ordinarySubKey(locals s 1%nat)=true ->
 step p(exec p fuel)(subValBody binderName boolName listName stringName slotName)s=Ok(q,t) ->
 q=Returned[slotNatValue(heap s)(locals s 0%nat)(locals s 2%nat)] /\ heap t=heap s.
Proof.
 intros Slot Number Digits Ordinary Run;unfold ordinarySubKey in Ordinary.
 repeat rewrite andb_true_iff in Ordinary;destruct Ordinary as[[[B T]L]S].
 apply negb_true_iff in B,T,L,S.
 unfold subValBody in Run;cbn[step evalC evalE evalCmp bind]in Run.
 rewrite B in Run;cbn[step evalC evalCmp evalArgs evalE bind]in Run.
 rewrite T in Run;cbn[step evalC evalCmp evalArgs evalE bind]in Run.
 rewrite L in Run;cbn[step evalC evalCmp evalArgs evalE bind]in Run.
 rewrite S in Run;cbn[step evalC evalCmp evalArgs evalE bind]in Run.
 destruct(invoke p(exec p fuel)slotName[locals s 0%nat;locals s 2%nat]s)as[[values after]|error]eqn:Call;
 cbn[bind]in Run;[|discriminate].
 destruct(slot_nat_invoke p fuel slotName numName digitsName s(locals s 0%nat)(locals s 2%nat)
 values after Slot Number Digits Call)as[Values Same];subst values after.
 cbn[step evalArgs evalE bind setLocs setLoc locals Nat.eqb hd tl]in Run.
 inversion Run;subst;split;reflexivity.
Qed.
Theorem sub_val_numeric_invoke p fuel name binderName boolName listName stringName slotName numName digitsName s position key value values final :
 lookup p name=Some(exactSubVal binderName boolName listName stringName slotName) ->
 lookup p slotName=Some(exactSlotNat numName) ->lookup p numName=Some(exactNumEnd digitsName) ->
 lookup p digitsName=Some(exactSkip decimalClasses) ->ordinarySubKey key=true ->
 invoke p(exec p fuel)name[position;key;value]s=Ok(values,final) ->
 values=[slotNatValue(heap s)position value] /\ final=s.
Proof.
 intros Lookup Slot Number Digits Ordinary Run.
 apply invoke_body with(fd:=exactSubVal binderName boolName listName stringName slotName)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Values Final]]]];destruct fuel;[discriminate|].
 change(step p(exec p fuel)(subValBody binderName boolName listName stringName slotName)
 (State(heap s)(localsInit[position;key;value]))=Ok(signal,last))in Body.
 destruct(sub_val_numeric_body p fuel binderName boolName listName stringName slotName numName digitsName
 (State(heap s)(localsInit[position;key;value]))signal last Slot Number Digits Ordinary Body)as[Signal Memory].
 subst signal;cbn[retVal]in Values;subst values final;split;[reflexivity|].
 rewrite Memory;destruct s;reflexivity.
Qed.
End AguaLFrontSubValNumeric.
Print Assumptions AguaLFrontSubValNumeric.sub_val_numeric_invoke.
