(** The external PUSH prefix preserves the represented source memory and
    all bytes outside its actual 24-byte write interval. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64MemoryOwnership X64Frames X64RegFrame X64FullFrame X64CallHoare X64Ownership
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLExternalMemory AguaLExternalMemoryFrame AguaLTrampolineSavePhysical
  AguaLTrampolinePush AguaLTrampolinePushMemory.
Import X64Words X64 X64MemoryOwnership X64Frames X64RegFrame X64FullFrame X64CallHoare X64Ownership
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLExternalMemory AguaLExternalMemoryFrame AguaLTrampolineSavePhysical
  AguaLTrampolinePush AguaLTrampolinePushMemory.
Set Implicit Arguments.
Module AguaLTrampolinePushPhysical.
Theorem push_physical_frame d sp : U (regs d RSP)=Z.of_nat sp -> (24<=sp)%nat ->
  FullFrame (oneReg RSP) (region (address (sp-24)) 24) d (pushedState d).
Proof.
  intros SP Room; constructor.
  - intros r Other; unfold pushedState,pushTwo,pushOne; rewrite !call_register by exact Other; reflexivity.
  - intros q Outside; rewrite (@pushed_memory d sp SP Room); apply pushed_memory_outside,Outside.
  - reflexivity.
Qed.
Lemma push_ownership d : Keeps d (pushedState d).
Proof.
  unfold pushedState,pushTwo,pushOne,Keeps; cbn [callState dmem setMem setReg];
    repeat (eapply ownership_trans; [|apply store_ownership]); apply ownership_refl.
Qed.
Theorem push_physical_memory G m d sp : LayoutOk G -> MemRel G m (dmem d) ->
  U (regs d RSP)=Z.of_nat sp -> (24<=sp)%nat -> ExternalBlock G (sp-24)%nat 24 ->
  (Z.of_nat sp<wordModulus)%Z -> MemRel G m (dmem (pushedState d)).
Proof.
  intros L Memory SP Room Block Fit; eapply external_memory_full_frame; [exact L|exact Memory| |apply push_physical_frame; eassumption|apply push_ownership].
  apply external_block_addresses; [exact Block|replace (sp-24+24)%nat with sp by lia; exact Fit].
Qed.
Print Assumptions push_physical_memory.
End AguaLTrampolinePushPhysical.
