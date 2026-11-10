(** Successful ca_setup executes its guards, every table store, and the real
    jump to ca_enter. Its postcondition retains the concrete initialized heap. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare X64BranchHoare X64JumpHoare
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout AguaLAbiStub AguaLAbiHead
  AguaLAbiDescriptorValues AguaLAbiDescriptorMemory AguaLAbiMemoryFrame AguaLAbiInitialHeap
  AguaLAbiInitialize AguaLAbiHeadInitialize AguaLAbiTail.
Import ListNotations X64Words X64 X64Hoare X64BranchHoare X64JumpHoare
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout AguaLAbiStub AguaLAbiHead
  AguaLAbiDescriptorValues AguaLAbiDescriptorMemory AguaLAbiMemoryFrame AguaLAbiInitialHeap
  AguaLAbiInitialize AguaLAbiHeadInitialize AguaLAbiTail.
Open Scope string_scope.
Open Scope list_scope.
Set Implicit Arguments.
Module AguaLAbiSetup.
Definition SetupEntered t base inputPointer pinPointer input pins original ready :=
  exists initialized,Initialized t base inputPointer pinPointer input pins original initialized /\ ready=setupEnterState initialized.
Theorem abi_setup_correct t original base size inputPointer pinPointer input pins :
  abiTabOk t=true -> abiIO t=true -> SetupFits t original ->
  AbiGeom t base size inputPointer (List.length input) pinPointer (List.length pins) ->
  SetupRegisters (regs original) base inputPointer (List.length input) pinPointer (List.length pins) ->
  ZeroRegion (dmem original) base size ->
  (forall i b,nth_error input i=Some b -> dmem original (address (inputPointer+i))=Some b) ->
  (forall i b,nth_error pins i=Some b -> dmem original (address (pinPointer+i))=Some b) ->
  BranchTriple (abiStub t) "ca_enter" true (fun d=>d=original)
    (SetupEntered t base inputPointer pinPointer input pins original).
Proof.
  intros Check IO Fits Geometry Registers Zero Input Pins.
  unfold abiStub; rewrite abi_tail_parts,!app_assoc.
  apply branch_taken_suffix; eapply triple_branch_bind; [eapply abi_head_initialize_correct; eauto|].
  intros initialized Init; eapply branch_weaken; [intros d Eq; exact Eq| |apply setup_enter_correct].
  intros ready Eq; exists initialized; auto.
Qed.
Theorem setup_entered_fields t base inputPointer pinPointer input pins original ready :
  SetupRegisters (regs original) base inputPointer (List.length input) pinPointer (List.length pins) ->
  SetupEntered t base inputPointer pinPointer input pins original ready ->
  regs ready RDI=address base /\ regs ready RSI=W (Z.of_nat abiFuelM) /\
  (forall r,r<>RAX -> r<>RDI -> r<>RSI -> regs ready r=regs original r) /\
  zmms ready=zmms original /\
  LayoutOk (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins)) /\
  MemRel (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins))
    (initialHeap t input pins) (dmem ready) /\
  AbiDescriptors (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins)) (dmem ready) /\
  dmem ready=initializedMemory (regs original) t (dmem original).
Proof.
  intros Registers [initialized [Init ->]].
  destruct (setup_enter_fields initialized) as [Base [Fuel [Memory [Vectors Other]]]].
  split.
  - rewrite Base,(initialized_registers Init (r:=R8) ltac:(discriminate)); exact (setup_register_base _ _ _ _ _ _ Registers).
  - split; [exact Fuel|]. split.
    + intros r A D I; rewrite Other by assumption; exact (initialized_registers Init A).
    + split; [rewrite Vectors; exact (initialized_zmms Init)|].
      split; [exact (initialized_layout Init)|].
      split; [rewrite Memory; exact (initialized_memory Init)|].
      split; rewrite Memory; [exact (initialized_descriptors Init)|exact (initialized_bytes Init)].
Qed.
Print Assumptions abi_setup_correct.
End AguaLAbiSetup.
