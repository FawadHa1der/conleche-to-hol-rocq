(** Exact successful ca_setup byte effect for any mapped input memory, not
    just zeros. Semantic heap representations are derived separately. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare X64BranchHoare X64JumpHoare AguaLGenContract
  AguaLAbiLayout AguaLAbiStub AguaLAbiHead AguaLAbiStores AguaLAbiStoreMemory AguaLAbiStoresExec
  AguaLAbiDescriptorMemory AguaLAbiHeadOwned AguaLAbiTail.
Import ListNotations X64Words X64 X64Hoare X64BranchHoare X64JumpHoare AguaLGenContract
  AguaLAbiLayout AguaLAbiStub AguaLAbiHead AguaLAbiStores AguaLAbiStoreMemory AguaLAbiStoresExec
  AguaLAbiDescriptorMemory AguaLAbiHeadOwned AguaLAbiTail.
Open Scope string_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLAbiExecute.
Record SetupExecuted t before after : Prop := {
  executed_table : regs after RDI=regs before R8;
  executed_fuel : regs after RSI=W (Z.of_nat abiFuelM);
  executed_regs : forall r,r<>RAX -> r<>RDI -> r<>RSI -> regs after r=regs before r;
  executed_zmms : zmms after=zmms before;
  executed_memory : dmem after=initializedMemory (regs before) t (dmem before)
}.
Theorem setup_execute_correct t d : SetupFits t d -> SetupOwned 0 (abiVals t) d ->
  BranchTriple (abiStub t) "ca_enter" true (fun u=>u=d) (SetupExecuted t d).
Proof.
  intros Fits Own; unfold abiStub; rewrite abi_tail_parts,!app_assoc; apply branch_taken_suffix.
  eapply triple_branch_bind.
  - eapply triple_bind; [apply abi_head_correct,Fits|]; intros u ->.
    apply abi_stores_correct; apply setup_owned_head,Own.
  - intros initialized Stores; eapply branch_weaken; [intros u Eq; exact Eq| |apply setup_enter_correct].
    intros ready ->; destruct (setup_enter_fields initialized) as [Table [Fuel [Memory [Vectors Registers]]]].
    destruct (abi_head_fields t d) as [HeadMemory [HeadVectors [_ HeadRegisters]]].
    constructor.
    + rewrite Table,(setup_stores_regs Stores) by discriminate; apply HeadRegisters; discriminate.
    + exact Fuel.
    + intros r A D I; rewrite Registers by assumption; rewrite (setup_stores_regs Stores) by assumption; apply HeadRegisters,A.
    + rewrite Vectors,(setup_stores_zmms Stores); exact HeadVectors.
    + rewrite Memory,(setup_stores_memory Stores); apply initialized_head_same.
Qed.
Print Assumptions setup_execute_correct.
End AguaLAbiExecute.
