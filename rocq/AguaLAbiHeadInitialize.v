(** Head guards preserve the exact incoming buffer and zero-region facts;
    their only general-purpose register change is the scratch RAX. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare AguaLGenContract AguaLPhysicalLayout
  AguaLAbiLayout AguaLAbiStub AguaLAbiHead AguaLAbiStores AguaLAbiStoreMemory
  AguaLAbiDescriptorValues AguaLAbiDescriptorMemory AguaLAbiMemoryFrame AguaLAbiInitialHeap AguaLAbiInitialize.
Import ListNotations X64Words X64 X64Hoare AguaLGenContract AguaLPhysicalLayout
  AguaLAbiLayout AguaLAbiStub AguaLAbiHead AguaLAbiStores AguaLAbiStoreMemory
  AguaLAbiDescriptorValues AguaLAbiDescriptorMemory AguaLAbiMemoryFrame AguaLAbiInitialHeap AguaLAbiInitialize.
Set Implicit Arguments.
Module AguaLAbiHeadInitialize.
Lemma head_setup_registers t registers base input n pins np :
  SetupRegisters (regs registers) base input n pins np ->
  SetupRegisters (regs (headState t registers)) base input n pins np.
Proof. intros [Base Input N Pins NP]; constructor; assumption. Qed.
Lemma initialized_head_transport t base inputPointer pinPointer input pins original ready :
  Initialized t base inputPointer pinPointer input pins (headState t original) ready ->
  Initialized t base inputPointer pinPointer input pins original ready.
Proof.
  intro Init; destruct (abi_head_fields t original) as [Memory [Vectors [Rax Registers]]]; constructor.
  - intros r H; rewrite (initialized_registers Init H); apply Registers,H.
  - rewrite (initialized_zmms Init); exact Vectors.
  - exact (initialized_layout Init).
  - exact (initialized_memory Init).
  - exact (initialized_descriptors Init).
  - rewrite (initialized_bytes Init),Memory; unfold initializedMemory.
    apply setup_memory_registers; [exact Registers|apply abi_values_no_rax].
Qed.
Theorem abi_head_initialize_correct t original base size inputPointer pinPointer input pins :
  abiTabOk t=true -> abiIO t=true -> SetupFits t original ->
  AbiGeom t base size inputPointer (List.length input) pinPointer (List.length pins) ->
  SetupRegisters (regs original) base inputPointer (List.length input) pinPointer (List.length pins) ->
  ZeroRegion (dmem original) base size ->
  (forall i b,nth_error input i=Some b -> dmem original (address (inputPointer+i))=Some b) ->
  (forall i b,nth_error pins i=Some b -> dmem original (address (pinPointer+i))=Some b) ->
  Triple (abiHead t++storesCode 0 (abiVals t)) (fun d=>d=original)
    (Initialized t base inputPointer pinPointer input pins original).
Proof.
  intros Check IO Fits Geometry Registers Zero Input Pins.
  eapply triple_bind; [apply abi_head_correct,Fits|]; intros u ->.
  eapply triple_weaken; [intros d Eq; exact Eq|apply initialized_head_transport|].
  eapply abi_initialize_correct; try eassumption; apply head_setup_registers,Registers.
Qed.
Print Assumptions abi_head_initialize_correct.
End AguaLAbiHeadInitialize.
