(** The actual recursive control sum reads the exact bounded number of
    counters and retains the complete machine state. Addresses use word arithmetic. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted AguaLFrontIdGet
 AguaLFrontInductiveFindLastIndex AguaLStoreFuelCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted AguaLFrontIdGet
 AguaLFrontInductiveFindLastIndex AguaLStoreFuelCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLControlSum.
Local Opaque invoke exec ld64 W U eqb add sub.
Theorem control_sum p fuel:
 lookup p "ctl_sum"=Some exactControlSum->forall s start count returned final,
 Z.of_nat count<wordModulus->
 invoke p(exec p fuel)"ctl_sum"[start;W(Z.of_nat count)]s=Ok(returned,final)->
 final=s/\returned=[controlSum(heap s)start count].
Proof.
 intro Lookup;induction fuel as[|fuel IH];intros s start count returned final Bound Run.
 - exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run).
 - apply invoke_body with(fd:=exactControlSum)in Run;[|exact Lookup].
   destruct Run as[signal[last[Body[Returned Final]]]].
   rewrite exec_unroll in Body;change(body exactControlSum)with controlSumBody in Body.
   destruct count as[|count].
   + cbn[controlSumBody step evalC evalCmp evalE evalArgs bind heap locals localsInit nth]in Body.
     rewrite eqb_refl in Body;cbn[bind]in Body;injection Body as Signal Last;subst signal last final.
     cbn[retVal]in Returned;split;[destruct s;reflexivity|exact Returned].
   + assert(Nonzero:eqb(W(Z.of_nat(Datatypes.S count)))(W 0)=false).
     { apply(proj2(eqb_false _ _));intro Zero;apply(f_equal U)in Zero;rewrite U_W,Z.mod_small in Zero by lia.
       change(U(W 0))with 0 in Zero;lia. }
     cbn[controlSumBody step evalC evalCmp evalE evalBin evalArgs bind heap locals localsInit nth]in Body.
     rewrite Nonzero in Body;cbn[bind step evalArgs evalE evalBin heap locals localsInit nth]in Body;rewrite previous_word in Body by exact Bound.
     destruct(invoke p(exec p fuel)"ctl_sum"[add start(W 1);W(Z.of_nat count)](AguaL.State(heap s)(localsInit[start;W(Z.of_nat(Datatypes.S count))])))as[[values after]|error]eqn:Call;cbn[bind]in Body;[|discriminate Body].
     destruct(IH(AguaL.State(heap s)(localsInit[start;W(Z.of_nat(Datatypes.S count))]))(add start(W 1))count values after ltac:(lia)Call)as[After Values];subst after values.
     cbn[heap setLocs setLoc locals Nat.eqb hd tl localsInit nth]in Body.
     destruct(ld64(heap s)(tier0 1)start)as[value|error]eqn:Read;cbn[bind]in Body;[|discriminate Body].
     pose proof(front_id_ld64 _ _ _ _ Read)as Value.
     injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned.
     split;[destruct s;reflexivity|cbn[controlSum];rewrite Value;exact Returned].
Qed.
End AguaLControlSum.
Print Assumptions AguaLControlSum.control_sum.
