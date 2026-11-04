(** Finite table minima persist through the proved source size invariant,
    including arbitrary normal call/loop execution. *)
From ConLeche Require Import AguaL AguaLBceFacts AguaLInitialFlow AguaLMemoryState.
Import AguaLBceFacts AguaLInitialFlow AguaLMemoryState.
Set Implicit Arguments.
Module AguaLMinimumFlow.
Theorem minimum_table_sizes t l l' : MinimumTable t l -> SameSizes l l' -> MinimumTable t l'.
Proof. intros Minimum Sizes a n Member; rewrite (proj2 Sizes); apply Minimum,Member. Qed.
Theorem minimum_table_step p fuel s l signal l' t : MinimumTable t l ->
  AguaL.step p (AguaL.exec p fuel) s l=AguaL.Ok (signal,l') -> MinimumTable t l'.
Proof. intros Minimum Run; eapply minimum_table_sizes; [exact Minimum|eapply step_same_sizes,Run]. Qed.
Print Assumptions minimum_table_step.
End AguaLMinimumFlow.
