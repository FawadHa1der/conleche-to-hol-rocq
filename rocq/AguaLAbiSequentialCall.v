(** Exact physical ca_check_seq calling convention from Final/SeqAbi.lean.
    The prefix of the table region is mapped; no zero-memory or input-buffer
    separation premise is added for this in-place phase. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryOwnership AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiGeometry AguaLAbiStores AguaLAbiStoreMemory AguaLAbiRomMemory AguaLAbiValueBounds AguaLAbiSequential.
Import ListNotations X64Words X64 X64Memory X64MemoryOwnership AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiGeometry AguaLAbiStores AguaLAbiStoreMemory AguaLAbiRomMemory AguaLAbiValueBounds AguaLAbiSequential.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLAbiSequentialCall.
Record SeqCall t base size sp target d : Prop := {
  seq_call_need : abiNeed t<=size;
  seq_call_region_fit : (Z.of_nat (base+size)<wordModulus)%Z;
  seq_call_base : regs d R8=address base;
  seq_call_map : forall x,base<=x<base+2^31 -> Owned (dmem d) (address x);
  seq_call_stack : regs d RSP=address sp;
  seq_call_return : load 8 (dmem d) (address sp)=Some (U target);
  seq_call_caller : forall x,sp-24<=x<sp+8 -> Owned (dmem d) (address x) /\ (x<base \/ base+size<=x);
  seq_call_stack_room : 24<=sp;
  seq_call_stack_fit : (Z.of_nat (sp+8)<wordModulus)%Z
}.
Theorem seq_stores_owned t base size sp target d out hdrf ctlf hw : abiTabOk t=true ->
  SeqCall t base size sp target d -> SetupOwned 0 (seqVals t out hdrf ctlf hw) d.
Proof.
  intros Check Call i Index.
  pose proof (@abi_values_table_bound t Check) as Count.
  destruct (@abi_table_checked t Check) as [_ [Table _]].
  rewrite seq_values_length in Index.
  apply load_owned; intros j J.
  change (Owned (dmem d) (offset (setupCell (regs d) (0+8*i)) j)).
  rewrite (@setup_cell_natural (regs d) base _ (seq_call_base _ _ _ _ _ _ Call)),address_offset.
  apply (seq_call_map _ _ _ _ _ _ Call); lia.
Qed.
Print Assumptions seq_stores_owned.
End AguaLAbiSequentialCall.
