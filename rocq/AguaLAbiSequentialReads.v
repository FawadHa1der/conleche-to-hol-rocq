(** Resolve phase-B word reads through the exact source-heap alias and the
    proved initializer write frame; globals likewise survive those stores. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64MemoryFrames AguaL AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiGeometry AguaLAbiValueBounds AguaLAbiMemoryFrame AguaLAbiRegionMemory
  AguaLAbiSequential AguaLAbiSequentialDescriptors AguaLAbiSequentialStores AguaLAbiSequentialHeapShape AguaLAbiSequentialWordFrame.
Import ListNotations X64Words X64 X64MemoryFrames AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiGeometry AguaLAbiValueBounds AguaLAbiMemoryFrame AguaLAbiRegionMemory
  AguaLAbiSequential AguaLAbiSequentialDescriptors AguaLAbiSequentialStores AguaLAbiSequentialHeapShape AguaLAbiSequentialWordFrame.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLAbiSequentialReads.
Local Opaque Nat.pow abiSlot abiStack abiWords abiNeed.
Theorem seq_initializer_word_read t registers base size input n pins np out hdrf ctlf hw m raw a i value :
  abiTabOk t=true -> seqParamsOk t out hdrf ctlf hw=true -> abiNeed t<=size -> (Z.of_nat (base+size)<wordModulus)%Z ->
  registers R8=address base -> MemRel (abiLayout t base input n pins np) m raw -> dom64 t a=true ->
  nth_error (AguaL.words (seqMem0 m out hdrf ctlf hw) a) i=Some value ->
  load 8 (seqInitializedMemory registers t out hdrf ctlf hw raw)
    (address (arrayAddress (seqLayout t base out hdrf ctlf hw) (pos64 t a)+8*i))=Some (U value).
Proof.
  intros Check Params Need Fit Base Memory Dom At.
  destruct (seq_word_alias t base input n pins np out hdrf ctlf hw m a i value Check Params Dom At)
    as [old [OldDom [OldAt Address]]].
  rewrite Address; destruct (@abi_table_checked t Check) as [NB _].
  pose proof (@table_pos64_bounds t old OldDom) as [Low High].
  assert (Bound:i<List.length (AguaL.words m old)) by (apply nth_error_Some; rewrite OldAt; discriminate).
  rewrite (mem_size64 Memory _ OldDom) in Bound.
  rewrite (seq_initializer_word_load t registers base size input n pins np out hdrf ctlf hw raw (pos64 t old) i
    Check Need Fit Base ltac:(lia) High Bound).
  eapply (mem_get64 Memory); eassumption.
Qed.
Theorem seq_initializer_global_load t registers base size input n pins np out hdrf ctlf hw raw g :
  abiTabOk t=true -> abiNeed t<=size -> (Z.of_nat (base+size)<wordModulus)%Z -> registers R8=address base -> g<ng t ->
  load 8 (seqInitializedMemory registers t out hdrf ctlf hw raw)
    (address (globalAddress (abiLayout t base input n pins np) g))=
  load 8 raw (address (globalAddress (abiLayout t base input n pins np) g)).
Proof.
  intros Check Need Fit Base Gg.
  assert (Positive:(0<wordModulus)%Z) by (unfold wordModulus; lia).
  assert (Geometry:AbiGeom t base size 0 0 0 0) by (constructor; try lia; intros x H; lia).
  apply load_ext; intros j J; rewrite address_offset.
  assert (Cell:InGlobal (abiLayout t base input n pins np) (globalAddress (abiLayout t base input n pins np) g+j))
    by (apply global_cell; assumption).
  pose proof (@abi_table_region t base size 0 0 0 0 _ Check Geometry (global_in_table Cell)) as Region.
  pose proof (abi_values_within_region t base size 0 0 0 0 Check Geometry) as Count.
  eapply seq_initialized_outside; [exact Base|rewrite seq_values_length; lia|lia|].
  right; rewrite seq_values_length,abi_values_size.
  unfold globalAddress,globalStart,resultStart,descriptorEnd,abiLayout; cbn [tableAddress layoutTable]; lia.
Qed.
Print Assumptions seq_initializer_word_read.
Print Assumptions seq_initializer_global_load.
End AguaLAbiSequentialReads.
