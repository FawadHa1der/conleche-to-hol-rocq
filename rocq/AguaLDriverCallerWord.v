(** The caller's original return slot is disjoint from the represented
    heap in both driver phases. These facts come from the actual incoming
    ABI intervals, with no new buffer premise for the sequential phase. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Frames AguaLPhysicalLayout AguaLPhysicalRegions AguaLProtectedMemory
  AguaLExternalMemoryFrame AguaLAbiLayout AguaLAbiCall AguaLAbiCallerLayout
  AguaLAbiSequential AguaLAbiSequentialCall AguaLAbiSequentialRegions.
Import X64Words X64 X64Memory X64Frames AguaLPhysicalLayout AguaLPhysicalRegions AguaLProtectedMemory
  AguaLExternalMemoryFrame AguaLAbiLayout AguaLAbiCall AguaLAbiCallerLayout
  AguaLAbiSequential AguaLAbiSequentialCall AguaLAbiSequentialRegions.
Unset Implicit Arguments.
Module AguaLDriverCallerWord.
Theorem driver_abi_return_word t base size inputPointer pinPointer sp input pins target original :
  abiTabOk t=true -> AbiCall base size inputPointer pinPointer sp input pins target original ->
  (abiNeed t<=size)%nat ->
  HeapDisjointAddresses (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins))
    (region (address sp) 8).
Proof.
  intros Check Call Need q [j [J ->]].
  rewrite coordinate_offset by (pose proof (call_stack_fit Call); lia).
  destruct (abi_caller_separation t base size inputPointer pinPointer sp input pins target original (sp+j)
    Check Call Need ltac:(lia)) as [_ [Arrays Table]]; split; assumption.
Qed.
Theorem driver_seq_return_word t base size sp target original out hdrf ctlf hw :
  abiTabOk t=true -> seqParamsOk t out hdrf ctlf hw=true -> SeqCall t base size sp target original ->
  HeapDisjointAddresses (seqLayout t base out hdrf ctlf hw) (region (address sp) 8).
Proof.
  intros Check Params Call q [j [J ->]].
  rewrite coordinate_offset by (pose proof (seq_call_stack_fit _ _ _ _ _ _ Call); lia).
  destruct (seq_call_caller _ _ _ _ _ _ Call (sp+j)%nat ltac:(lia)) as [_ Separate].
  destruct (seq_region_separation t base size out hdrf ctlf hw (sp+j) Check Params
    (seq_call_need _ _ _ _ _ _ Call) (seq_call_region_fit _ _ _ _ _ _ Call) Separate)
    as [_ [Arrays Table]]; split; assumption.
Qed.
Print Assumptions driver_abi_return_word.
Print Assumptions driver_seq_return_word.
End AguaLDriverCallerWord.
