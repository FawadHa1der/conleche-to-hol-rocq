(** Construct the compiler's complete physical entry contract from the
    actual sequential call, the proved descriptor initialization and its
    concrete memory frame. No zeroed region or input-buffer premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineInput AguaLExternalMask
  AguaLAbiLayout AguaLAbiArrayBounds AguaLAbiRegionMemory AguaLAbiDescriptorMemory
  AguaLAbiSequential AguaLAbiSequentialCall AguaLAbiSequentialRegions.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineInput AguaLExternalMask
  AguaLAbiLayout AguaLAbiArrayBounds AguaLAbiRegionMemory AguaLAbiDescriptorMemory
  AguaLAbiSequential AguaLAbiSequentialCall AguaLAbiSequentialRegions.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLAbiSequentialInput.
Local Opaque Nat.pow abiSlot abiStack abiWords abiNeed.
Definition seqCallerMask sp q := exists x,sp-24<=x<sp+8 /\ q=address x.
Theorem seq_trampoline_input t base size sp target original ready out hdrf ctlf hw :
  abiTabOk t=true -> seqParamsOk t out hdrf ctlf hw=true -> SeqCall t base size sp target original ->
  regs ready RDI=address base -> regs ready RSP=regs original RSP ->
  AbiDescriptors (seqLayout t base out hdrf ctlf hw) (dmem ready) ->
  MemoryOn (seqCallerMask sp) (dmem original) (dmem ready) ->
  TrampolineInput (seqLayout t base out hdrf ctlf hw) [] sp target ready.
Proof.
  intros Check Params Call Table Stack Descriptors Frame.
  pose proof (seq_call_need _ _ _ _ _ _ Call) as Need.
  pose proof (seq_call_region_fit _ _ _ _ _ _ Call) as Fit.
  pose proof (seq_call_stack_fit _ _ _ _ _ _ Call) as StackFit.
  constructor.
  - rewrite Table,address_value; [reflexivity|lia].
  - rewrite Stack,(seq_call_stack _ _ _ _ _ _ Call),address_value; [reflexivity|lia].
  - exact (seq_call_stack_room _ _ _ _ _ _ Call).
  - exact StackFit.
  - intros x X; destruct (seq_call_caller _ _ _ _ _ _ Call x X) as [Owned Away]; split.
    + apply (mask_owns Frame),Owned.
    + eapply seq_region_separation; eassumption.
  - intros x X; destruct (seq_save_properties t base size out hdrf ctlf hw x Check Params Need Fit X)
      as [Mapped [Inside [NoStack NoArrays]]]; split.
    + apply (mask_owns Frame),(seq_call_map _ _ _ _ _ _ Call),Mapped.
    + split; [exact NoStack|split; [exact NoArrays|]].
      destruct (Nat.lt_ge_cases x (sp-24)); [auto|right].
      destruct (Nat.le_gt_cases (sp+8) x); [assumption|].
      destruct (seq_call_caller _ _ _ _ _ _ Call x ltac:(lia)) as [_ Away]; lia.
  - pose proof (seq_empty_geometry t base size Need Fit) as Geometry.
    pose proof (@abi_table_region_bound t base size 0 0 0 0 Check Geometry).
    change (Z.of_nat (tableEnd (abiLayout t base 0 0 0 0)+32)<wordModulus)%Z.
    rewrite abi_table_size; lia.
  - pose proof (abi_descriptor_top _ _ Descriptors) as Top.
    unfold tableCell in Top; rewrite Z.add_0_r in Top; exact Top.
  - intros j J; cbn in J; lia.
  - reflexivity.
  - rewrite <-(seq_call_return _ _ _ _ _ _ Call); apply load_ext; intros j J; rewrite address_offset.
    apply (mask_same Frame); exists (sp+j); split; [lia|reflexivity].
Qed.
Print Assumptions seq_trampoline_input.
End AguaLAbiSequentialInput.
