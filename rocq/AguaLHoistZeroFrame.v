(** The complete preparation workspace clearing sequence retains all low
    frontend arrays, all array lengths, and every input byte. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord AguaLBceState AguaLFrontLowArrayFrame AguaLHoistZero.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord AguaLBceState AguaLFrontLowArrayFrame AguaLHoistZero.
Unset Implicit Arguments.
Module AguaLHoistZeroFrame.
Theorem hoist_zero_low_arrays n m base index:LowArrayFrame m(hoistZeroMemory m base index n).
Proof.
 revert m index;induction n as[|n IH];intros m index a Low;[reflexivity|].
 cbn[hoistZeroMemory];rewrite(IH _ _ a Low);apply words_set64_other.
 intro Same;apply(f_equal arr)in Same;cbn[arr tier0]in Same;lia.
Qed.
Theorem hoist_zero_sizes n m base index a:
 List.length(words(hoistZeroMemory m base index n)a)=List.length(words m a).
Proof. revert m index;induction n;intros;[reflexivity|cbn[hoistZeroMemory];rewrite IHn;apply size_set64]. Qed.
Theorem hoist_zero_bytes n m base index a:bytes(hoistZeroMemory m base index n)a=bytes m a.
Proof. revert m index;induction n;intros;[reflexivity|cbn[hoistZeroMemory];rewrite IHn;reflexivity]. Qed.
End AguaLHoistZeroFrame.
Print Assumptions AguaLHoistZeroFrame.hoist_zero_low_arrays.
