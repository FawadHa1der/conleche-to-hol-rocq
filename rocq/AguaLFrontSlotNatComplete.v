(** Finite execution of numeric field validation through its actual
    num_end and skip_digits callees, including all progress failures. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontNumEndComplete AguaLFrontSlotNatCode AguaLFrontSlotNatExecution.
Import ListNotations X64Words AguaL AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontNumEndComplete AguaLFrontSlotNatCode AguaLFrontSlotNatExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSlotNatComplete.
Local Opaque word byte U W eqb numEndValue.
Theorem slot_nat_body_complete p fuel numName digitsName s:
 lookup p numName=Some(exactNumEnd digitsName) ->lookup p digitsName=Some(exactSkip decimalClasses) ->
 exists q t,step p(exec p(Datatypes.S(Datatypes.S fuel)))(slotNatBody numName)s=Ok(q,t).
Proof.
 intros Number Digits;unfold slotNatBody;cbn[step evalArgs evalE bind].
 rewrite(num_end_complete p fuel numName digitsName s(locals s 1)Number Digits).
 cbn[step evalC evalE evalCmp evalArgs bind setLocs setLoc locals heap Nat.eqb hd tl].
 destruct(eqb(numEndValue(heap s)(locals s 1))(locals s 1));
 cbn[step evalC evalE evalCmp evalArgs bind setLoc locals Nat.eqb];[eauto|].
 destruct(U(locals s 0)<?U(numEndValue(heap s)(locals s 1)));
 cbn[step evalArgs evalE bind setLoc locals Nat.eqb];eauto.
Qed.
Theorem slot_nat_complete p fuel name numName digitsName s key index:
 lookup p name=Some(exactSlotNat numName) ->lookup p numName=Some(exactNumEnd digitsName) ->
 lookup p digitsName=Some(exactSkip decimalClasses) ->
 invoke p(exec p(Datatypes.S(Datatypes.S(Datatypes.S fuel))))name[key;index]s=
 Ok([slotNatValue(heap s)key index],s).
Proof.
 intros Lookup Number Digits.
 destruct(slot_nat_body_complete p fuel numName digitsName(State(heap s)(localsInit[key;index]))Number Digits)as[q[t Run]].
 destruct(slot_nat_body p(Datatypes.S(Datatypes.S fuel))numName digitsName
  (State(heap s)(localsInit[key;index]))q t Number Digits Run)as[Signal Heap].
 subst q;unfold invoke;rewrite Lookup.
 change(bind(step p(exec p(Datatypes.S(Datatypes.S fuel)))(slotNatBody numName)(State(heap s)(localsInit[key;index])))
  (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=
  Ok([slotNatValue(heap s)key index],s)).
 rewrite Run;cbn[bind retVal heap locals localsInit nth];rewrite Heap;destruct s;reflexivity.
Qed.
End AguaLFrontSlotNatComplete.
Print Assumptions AguaLFrontSlotNatComplete.slot_nat_complete.
