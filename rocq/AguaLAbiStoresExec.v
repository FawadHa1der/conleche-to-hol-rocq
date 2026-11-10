(** Execution of the actual ABI's complete consecutive-store sequence.  The
    initial values of incoming registers are retained across scratch writes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64 X64Hoare X64FullFrame AguaLGenContract
  AguaLAbiStores AguaLAbiStoreStep AguaLAbiStoreMemory.
Import ListNotations X64 X64Hoare X64FullFrame AguaLGenContract
  AguaLAbiStores AguaLAbiStoreStep AguaLAbiStoreMemory.
Set Implicit Arguments.
Module AguaLAbiStoresExec.
Theorem setup_stores_correct off values d : Forall noRax values -> SetupOwned off values d ->
  Triple (storesCode off values) (fun t=>t=d) (fun t=>SetupStoresResult off values d t).
Proof.
  intro Safe; revert off d; induction Safe as [|v values HeadSafe TailSafe IH]; intros off d Own.
  - cbn [storesCode]; eapply triple_weaken; [intros t E; exact E| |apply triple_nil].
    intros t ->; constructor; reflexivity.
  - cbn [storesCode]; eapply triple_bind.
    + apply setup_store_correct; specialize (Own 0 ltac:(cbn [List.length]; lia)).
      now rewrite Nat.mul_0_r,Nat.add_0_r in Own.
    + intros ready Head; pose proof (setup_store_frame Head) as Frame.
      eapply triple_weaken; [intros t E; exact E| |apply IH; eapply setup_owned_tail; eauto].
      intros t Tail; constructor.
      * intros r Different; rewrite (setup_stores_regs Tail Different).
        exact (full_regs Frame r Different).
      * rewrite (setup_stores_zmms Tail); exact (full_zmms Frame).
      * rewrite (setup_stores_memory Tail).
        rewrite (@setup_memory_registers (regs ready) (regs d) (off+8) values (dmem ready)).
        -- rewrite (setup_store_memory Head); reflexivity.
        -- intros r Different; exact (full_regs Frame r Different).
        -- exact TailSafe.
Qed.
Corollary abi_stores_correct table d : SetupOwned 0 (abiVals table) d ->
  Triple (storesCode 0 (abiVals table)) (fun t=>t=d)
    (fun t=>SetupStoresResult 0 (abiVals table) d t).
Proof. apply setup_stores_correct,abi_values_no_rax. Qed.
Print Assumptions setup_stores_correct.
End AguaLAbiStoresExec.
