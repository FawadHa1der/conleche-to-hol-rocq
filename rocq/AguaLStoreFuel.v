(** The literal validator fuel routine composes its three actual control
    sums. It returns the exact machine-word expression and changes no memory. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLFirstCallAccepted AguaLStoreFuelCode AguaLControlSum AguaLRuntimeSelectedReturn.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLFirstCallAccepted AguaLStoreFuelCode AguaLControlSum AguaLRuntimeSelectedReturn.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLStoreFuel.
Local Opaque invoke exec controlSum W U add.
Theorem store_fuel_body p fuel s signal final:
 lookup p "ctl_sum"=Some exactControlSum->step p(exec p fuel)storeFuelBody s=Ok(signal,final)->
 heap final=heap s/\signal=Returned[storeFuel(heap s)].
Proof.
 intros SumLookup Run.
 destruct(runtime_call_sequence p(exec p fuel)[0%nat]"ctl_sum"[Const(W 2);Const(W 4)]_ s[W 2;W 4]signal final eq_refl Run)
 as[values[first[Call Tail]]].
 destruct(control_sum p fuel SumLookup s(W 2)4 values first ltac:(unfold wordModulus;lia)Call)as[First Values];subst first values.
 destruct(runtime_call_sequence p(exec p fuel)[1%nat]"ctl_sum"[Const(W 16);Const(W 8)]_ (setLocs s[0%nat][controlSum(heap s)(W 2)4])[W 16;W 8]signal final eq_refl Tail)
 as[values[second[Call2 Tail2]]].
 destruct(control_sum p fuel SumLookup(setLocs s[0%nat][controlSum(heap s)(W 2)4])(W 16)8 values second ltac:(unfold wordModulus;lia)Call2)as[Second Values];subst second values.
 destruct(runtime_call_sequence p(exec p fuel)[2%nat]"ctl_sum"[Const(W 26);Const(W 8)]_ (setLocs(setLocs s[0%nat][controlSum(heap s)(W 2)4])[1%nat][controlSum(heap s)(W 16)8])[W 26;W 8]signal final eq_refl Tail2)
 as[values[third[Call3 Tail3]]].
 destruct(control_sum p fuel SumLookup(setLocs(setLocs s[0%nat][controlSum(heap s)(W 2)4])[1%nat][controlSum(heap s)(W 16)8])(W 26)8 values third ltac:(unfold wordModulus;lia)Call3)as[Third Values];subst third values.
 cbn[step evalArgs evalE evalBin bind setLocs setLoc heap locals localsInit nth Nat.eqb hd tl]in Tail3.
 injection Tail3 as Signal Final;subst signal final;split;reflexivity.
Qed.
Theorem store_fuel p fuel s returned final:
 lookup p "ctl_sum"=Some exactControlSum->lookup p "store_fuel"=Some exactStoreFuel->
 invoke p(exec p fuel)"store_fuel"[]s=Ok(returned,final)->final=s/\returned=[storeFuel(heap s)].
Proof.
 intros SumLookup Lookup Run;destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactStoreFuel)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 rewrite exec_unroll in Body;change(body exactStoreFuel)with storeFuelBody in Body.
 destruct(store_fuel_body p fuel(AguaL.State(heap s)(localsInit[]))signal last SumLookup Body)as[Heap Signal].
 subst signal final;cbn[retVal heap]in Heap,Returned|-*;rewrite Heap.
 split;[destruct s;reflexivity|exact Returned].
Qed.
End AguaLStoreFuel.
Print Assumptions AguaLStoreFuel.store_fuel.
