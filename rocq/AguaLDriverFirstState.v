(** The initial POP followed by the first CALL returns RSP to the original
    caller word. CALL writes its actual continuation there while retaining
    the driver's separately saved original destination. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryOwnership X64Frames X64FullFrame
  X64CallHoare AguaLStackFrames AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalRegions AguaLPhysicalGlobalRegions
  AguaLAbiLayout AguaLAbiCall AguaLAbiDescriptorValues AguaLAbiDriverMask AguaLExternalMask AguaLDriverSavedWords
  AguaLDriverEntry AguaLDriverEntryState AguaLDriverEntryMemory.
Import X64Words X64 X64Memory X64MemoryOwnership X64Frames X64FullFrame X64CallHoare
  AguaLStackFrames AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalRegions AguaLPhysicalGlobalRegions
  AguaLAbiLayout AguaLAbiCall AguaLAbiDescriptorValues AguaLAbiDriverMask AguaLExternalMask AguaLDriverSavedWords
  AguaLDriverEntry AguaLDriverEntryState AguaLDriverEntryMemory.
Set Implicit Arguments.
Module AguaLDriverFirstState.
Local Opaque Nat.pow abiSlot abiNeed.
Definition driverFirstState d need target destination := callState (driverEntryReady d need target) destination.
Lemma driver_first_call_address d need target : callSP (driverEntryReady d need target)=regs d RSP.
Proof. change (sub (add (regs d RSP) (W 8)) (W 8)=regs d RSP); apply add_sub_restore. Qed.
Lemma driver_first_stack d need target destination : regs (driverFirstState d need target destination) RSP=regs d RSP.
Proof. unfold driverFirstState; rewrite X64CallHoare.call_stack; apply driver_first_call_address. Qed.
Lemma driver_first_memory d need target destination :
  dmem (driverFirstState d need target destination)=
    store 8 (dmem (driverEntryReady d need target)) (regs d RSP) (U destination).
Proof. unfold driverFirstState,callState; cbn [dmem setMem]; rewrite driver_first_call_address; reflexivity. Qed.
Lemma driver_first_return d need target destination :
  load 8 (dmem (driverFirstState d need target destination)) (regs d RSP)=Some (U destination).
Proof. rewrite driver_first_memory; apply load_store_word. Qed.
Lemma driver_first_ownership t d base target destination : regs d R8=address base ->
  PreservesOwnership (dmem d) (dmem (driverFirstState d (address (abiNeed t)) target destination)).
Proof.
  intro Base; rewrite driver_first_memory; eapply ownership_trans;
    [exact (mask_owns (driver_entry_memory_frame t d base target Base))|apply store_ownership].
Qed.
Lemma driver_first_outside d need target destination q : ~region (regs d RSP) 8 q ->
  dmem (driverFirstState d need target destination) q=dmem (driverEntryReady d need target) q.
Proof.
  intro Outside; rewrite driver_first_memory; apply store_word_frame.
  intros j J Same; apply Outside; exists j; split; assumption.
Qed.
Local Opaque driverEntryReady driverFirstState.
Lemma driver_saved_caller_mask_general need base size inputPointer pinPointer sp input pins target d :
  AbiCall base size inputPointer pinPointer sp input pins target d -> (need+16<=size)%nat ->
  forall q,region (address (base+need)) 16 q -> ~region (address sp) 8 q.
Proof.
  intros Call Need q [i [I ->]] [j [J Same]].
  rewrite !address_offset in Same.
  pose proof (call_region_fit Call) as Region; pose proof (call_stack_fit Call) as Stack.
  apply address_injective in Same; [|lia|lia].
  destruct (call_caller Call (x:=(sp+j)%nat) ltac:(lia)) as [_ [Outside _]].
  lia.
Qed.
Lemma driver_mask_definition t base : DriverSavedMask t base=region (address (base+abiNeed t)) 16.
Proof. reflexivity. Qed.
Lemma driver_need_definition t : drvNeed t=(abiNeed t+16)%nat.
Proof. reflexivity. Qed.
Unset Implicit Arguments.
Lemma driver_saved_caller_mask t base size inputPointer pinPointer sp input pins target d :
  AbiCall base size inputPointer pinPointer sp input pins target d -> (drvNeed t<=size)%nat ->
  forall q,DriverSavedMask t base q -> ~region (address sp) 8 q.
Proof.
  intros Call Need.
  exact (@driver_saved_caller_mask_general (abiNeed t) base size inputPointer
    pinPointer sp input pins target d Call Need).
Qed.
Lemma driver_saved_store_frame t base sp m destination :
  (forall q,DriverSavedMask t base q -> ~region (address sp) 8 q) ->
  MemoryOn (DriverSavedMask t base) m (store 8 m (address sp) (U destination)).
Proof.
  intro Safe; constructor; [apply store_ownership|].
  intros q Saved; apply store_word_frame; intros j J Same.
  apply (Safe q Saved); exists j; split; assumption.
Qed.
Theorem driver_first_saved t base size inputPointer pinPointer sp input pins target d destination :
  AbiCall base size inputPointer pinPointer sp input pins target d -> (drvNeed t<=size)%nat ->
  DriverWords t base (regs d R15) target
    (dmem (driverFirstState d (address (abiNeed t)) target destination)).
Proof.
  intros Call Need.
  pose proof (setup_register_base _ _ _ _ _ _ (call_registers Call)) as Base.
  rewrite driver_first_memory,(call_stack Call).
  eapply driver_words_frame.
  - apply driver_saved_store_frame; eapply driver_saved_caller_mask; eassumption.
  - apply driver_ready_words,Base.
Qed.
Print Assumptions driver_first_saved.
End AguaLDriverFirstState.
