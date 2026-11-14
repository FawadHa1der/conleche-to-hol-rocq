(** Actual list-valued object-field dispatch calls the complete list scanner
    and returns its endpoint, dropping only the element count. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontNatListCode AguaLFrontNatListTotal AguaLFrontNatListResult AguaLFrontSubValCode.
Import ListNotations X64Words AguaL AguaLStage AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontNatListCode AguaLFrontNatListTotal AguaLFrontNatListResult AguaLFrontSubValCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubValList.
Local Opaque word byte U W eqb natListValue.
Theorem sub_val_list_body p fuel binderName boolName listName stringName slotName numName digitsName s q t:
 lookup p listName=Some(exactNatList numName) ->lookup p numName=Some(exactNumEnd digitsName) ->
 lookup p digitsName=Some(exactSkip decimalClasses) ->Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 locals s 1%nat=W 64 ->
 step p(exec p fuel)(subValBody binderName boolName listName stringName slotName)s=Ok(q,t) ->
 q=Returned[hd(W 0)(natListValue(heap s)(locals s 2%nat))] /\ heap t=heap s.
Proof.
 intros List Number Digits Size Key Run;unfold subValBody in Run;
 cbn[step evalC evalE evalCmp bind]in Run;rewrite Key in Run.
 assert(A:eqb(W 64)(W 5)=false)by reflexivity.
 assert(B:eqb(W 64)(W 37)=false)by reflexivity.
 rewrite A in Run;cbn[step evalC evalE evalCmp bind]in Run;rewrite Key,B in Run.
 cbn[step evalC evalE evalCmp bind]in Run;rewrite Key,eqb_refl in Run;
 cbn[step evalArgs evalE bind]in Run.
 destruct(invoke p(exec p fuel)listName[locals s 2%nat]s)as[[values after]|error]eqn:Call;
 cbn[bind]in Run;[|discriminate].
 destruct(nat_list_result p fuel listName numName digitsName s(locals s 2%nat)values after List Number Digits Size Call)
 as[Values Same];subst values after.
 destruct(nat_list_value_pair(heap s)(locals s 2%nat)Size)as[ending[count Pair]];rewrite Pair in Run|-*.
 cbn[step evalArgs evalE bind setLocs setLoc locals Nat.eqb hd tl]in Run|-*;
 inversion Run;subst;split;reflexivity.
Qed.
Theorem sub_val_list_invoke p fuel name binderName boolName listName stringName slotName numName digitsName
 s position value values final:
 lookup p name=Some(exactSubVal binderName boolName listName stringName slotName) ->
 lookup p listName=Some(exactNatList numName) ->lookup p numName=Some(exactNumEnd digitsName) ->
 lookup p digitsName=Some(exactSkip decimalClasses) ->Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke p(exec p fuel)name[position;W 64;value]s=Ok(values,final) ->
 values=[hd(W 0)(natListValue(heap s)value)] /\ final=s.
Proof.
 intros Name List Number Digits Size Run;
 apply invoke_body with(fd:=exactSubVal binderName boolName listName stringName slotName)in Run;[|exact Name].
 destruct Run as[signal[last[Body[Values Final]]]];destruct fuel;[discriminate|].
 change(step p(exec p fuel)(subValBody binderName boolName listName stringName slotName)
 (State(heap s)(localsInit[position;W 64;value]))=Ok(signal,last))in Body.
 destruct(sub_val_list_body p fuel binderName boolName listName stringName slotName numName digitsName
 (State(heap s)(localsInit[position;W 64;value]))signal last List Number Digits Size eq_refl Body)as[Signal Memory].
 subst signal;cbn[retVal]in Values;subst values final;split;[reflexivity|].
 rewrite Memory;destruct s;reflexivity.
Qed.
End AguaLFrontSubValList.
Print Assumptions AguaLFrontSubValList.sub_val_list_invoke.
