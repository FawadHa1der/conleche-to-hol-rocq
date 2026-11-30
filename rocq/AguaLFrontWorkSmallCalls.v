(** Workspace length bounds survive every actual source call, independently
    of its reads, writes, loops and recursion. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceFacts AguaLBcePostContract AguaLBcePost
 AguaLCapacity AguaLCapacityStage AguaLFrontInductiveWorkCode.
Import ListNotations X64Words AguaL AguaLBceFacts AguaLBcePostContract AguaLBcePost
 AguaLCapacity AguaLCapacityStage AguaLFrontInductiveWorkCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontWorkSmallCalls.
Theorem work_small_call p fuel name args s returned final array:
 invoke p(exec p fuel)name args s=Ok(returned,final)->WorkSmall(heap s)array->WorkSmall(heap final)array.
Proof.
 intros Run Small;destruct(@invoke_sizes p(exec p fuel)name args returned s final(fsound_exec p fuel)Run)as[_[_ Sizes]].
 unfold WorkSmall in *;rewrite Sizes;exact Small.
Qed.
Theorem work_small_capacity slots m array cons:
 In(CapacitySlot(tier0 array)cons)slots->CapacitiesN slots m->WorkSmall m array.
Proof.
 intros Member[Slots _];apply Forall_forall with(x:=CapacitySlot(tier0 array)cons)in Slots;[|exact Member].
 destruct Slots as[Bound _];unfold WorkSmall;cbn[capacityArray]in Bound;unfold wordModulus;lia.
Qed.
End AguaLFrontWorkSmallCalls.
Print Assumptions AguaLFrontWorkSmallCalls.work_small_call.
