(** Actual slot_nat validates its real num_end result and key-progress
    comparison, preserving the complete caller state. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontNumEndExecution AguaLFrontSlotNatCode.
Import ListNotations X64Words AguaL AguaLStage AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontNumEndExecution AguaLFrontSlotNatCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSlotNatExecution.
Local Opaque U W word byte numEndValue.
Theorem slot_nat_body p fuel numName digitsName s signal final :
 lookup p numName=Some(exactNumEnd digitsName) ->lookup p digitsName=Some(exactSkip decimalClasses) ->
 step p(exec p fuel)(slotNatBody numName)s=Ok(signal,final) ->
 signal=Returned[slotNatValue(heap s)(locals s 0)(locals s 1)] /\ heap final=heap s.
Proof.
 intros Number Digits Run;unfold slotNatBody in Run;unfold slotNatValue.
 cbn[step evalArgs evalE bind]in Run.
 destruct(invoke p(exec p fuel)numName[locals s 1]s)as[[values after]|error]eqn:Call;cbn[bind]in Run;[|discriminate].
 destruct(num_end_invoke p fuel numName digitsName s(locals s 1)values after Number Digits Call)as[Values Same].
 subst values after;cbn[step evalC evalE evalCmp evalArgs bind setLocs setLoc locals heap Nat.eqb hd tl]in Run.
 unfold X64Words.eqb in Run.
 destruct(U(numEndValue(heap s)(locals s 1))=?U(locals s 1))eqn:Empty;
 cbn[step evalC evalE evalCmp evalArgs bind setLoc locals Nat.eqb]in Run.
 - injection Run as Signal State;subst signal final;split;reflexivity.
 - destruct(U(locals s 0)<?U(numEndValue(heap s)(locals s 1)));
   cbn[step evalArgs evalE bind setLoc locals Nat.eqb]in Run;
   injection Run as Signal State;subst signal final;split;reflexivity.
Qed.
Theorem slot_nat_invoke p fuel name numName digitsName s key index values final :
 lookup p name=Some(exactSlotNat numName) ->lookup p numName=Some(exactNumEnd digitsName) ->
 lookup p digitsName=Some(exactSkip decimalClasses) ->
 invoke p(exec p fuel)name[key;index]s=Ok(values,final) ->
 values=[slotNatValue(heap s)key index] /\ final=s.
Proof.
 intros Lookup Number Digits Run;apply invoke_body with(fd:=exactSlotNat numName)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Values Final]]]];destruct fuel;[discriminate|].
 change(step p(exec p fuel)(slotNatBody numName)(State(heap s)(localsInit[key;index]))=Ok(signal,last))in Body.
 destruct(slot_nat_body p fuel numName digitsName(State(heap s)(localsInit[key;index]))signal last Number Digits Body)as[Signal Memory].
 subst signal;cbn[retVal]in Values;subst values final;split;[reflexivity|].
 rewrite Memory;destruct s;reflexivity.
Qed.
Print Assumptions slot_nat_invoke.
End AguaLFrontSlotNatExecution.
