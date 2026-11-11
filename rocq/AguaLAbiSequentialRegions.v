(** The in-place phase has no byte buffers. Every live array embeds in an
    old word slot; caller/save separation therefore follows from only the
    sequential ABI's region bounds. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLTable AguaLPhysicalLayout AguaLAbiLayout AguaLAbiGeometry
  AguaLAbiArraySlots AguaLAbiSeparation AguaLAbiArrayBounds AguaLAbiRegionMemory AguaLAbiCallerLayout
  AguaLAbiSequential AguaLAbiSequentialIndex AguaLAbiSequentialEmbedding.
Import X64Words AguaLTable AguaLPhysicalLayout AguaLAbiLayout AguaLAbiGeometry AguaLAbiArraySlots
  AguaLAbiSeparation AguaLAbiArrayBounds AguaLAbiRegionMemory AguaLAbiCallerLayout AguaLAbiSequential
  AguaLAbiSequentialIndex AguaLAbiSequentialEmbedding.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLAbiSequentialRegions.
Local Opaque Nat.pow abiSlot abiStack abiWords abiNeed.
Lemma seq_empty_geometry t base size : abiNeed t<=size -> (Z.of_nat (base+size)<wordModulus)%Z ->
  AbiGeom t base size 0 0 0 0.
Proof.
  intros Need Fit; assert (Positive:(0<wordModulus)%Z) by (unfold wordModulus; lia).
  constructor; try lia; intros x H; lia.
Qed.
Lemma seq_arrays_embedding t base out hdrf ctlf hw x : abiTabOk t=true ->
  seqParamsOk t out hdrf ctlf hw=true -> InArrays (seqLayout t base out hdrf ctlf hw) x ->
  InArrays (abiLayout t base 0 0 0 0) x.
Proof.
  intros Check Params [p [Bound At]].
  destruct (seq_live_array t base out hdrf ctlf hw p x At) as [Low _].
  destruct (seq_source_bounds t out hdrf ctlf hw p Params Low Bound) as [_ High].
  exists (seqSourceIndex t out hdrf p); split; [exact High|].
  eapply seq_array_embedding; eassumption.
Qed.
Theorem seq_region_separation t base size out hdrf ctlf hw x : abiTabOk t=true ->
  seqParamsOk t out hdrf ctlf hw=true -> abiNeed t<=size -> (Z.of_nat (base+size)<wordModulus)%Z ->
  (x<base \/ base+size<=x) ->
  ~InStack (seqLayout t base out hdrf ctlf hw) x /\
  ~InArrays (seqLayout t base out hdrf ctlf hw) x /\
  ~InTable (seqLayout t base out hdrf ctlf hw) x.
Proof.
  intros Check Params Need Fit Away; pose proof (seq_empty_geometry t base size Need Fit) as Geometry.
  split.
  - intro Stack; pose proof (@abi_stack_region t base size 0 0 0 0 x Check Geometry Stack); lia.
  - split.
    + intro Arrays; pose proof (seq_arrays_embedding t base out hdrf ctlf hw x Check Params Arrays) as Old.
      destruct Old as [p [Bound At]].
      destruct (@abi_array_locations t base 0 0 0 0 p x Check Bound At) as [[_ Empty]|[[_ Empty]|[Low Word]]]; try lia.
      pose proof (@abi_word_inside_region t base size 0 0 0 0 p x Check Geometry Low Bound Word); lia.
    + intro Table; pose proof (@abi_table_region t base size 0 0 0 0 x Check Geometry Table); lia.
Qed.
Theorem seq_save_properties t base size out hdrf ctlf hw x : abiTabOk t=true ->
  seqParamsOk t out hdrf ctlf hw=true -> abiNeed t<=size -> (Z.of_nat (base+size)<wordModulus)%Z ->
  tableEnd (seqLayout t base out hdrf ctlf hw)<=x<tableEnd (seqLayout t base out hdrf ctlf hw)+32 ->
  base<=x<base+2^31 /\ x<base+size /\
  ~InStack (seqLayout t base out hdrf ctlf hw) x /\ ~InArrays (seqLayout t base out hdrf ctlf hw) x.
Proof.
  intros Check Params Need Fit X; pose proof (seq_empty_geometry t base size Need Fit) as Geometry.
  change (tableEnd (abiLayout t base 0 0 0 0)<=x<tableEnd (abiLayout t base 0 0 0 0)+32) in X.
  pose proof (abi_table_start_bound t base 0 0 0 0).
  pose proof (abi_table_size t base 0 0 0 0).
  destruct (@abi_table_checked t Check) as [_ [Size _]].
  pose proof (abi_save_inside t base size 0 0 0 0 x Check Geometry X) as Inside.
  destruct (abi_save_separation t base size 0 0 0 0 x Check Geometry X) as [Stack Arrays].
  split; [lia|split; [lia|split; [exact Stack|]]].
  intro At; apply Arrays; eapply seq_arrays_embedding; eassumption.
Qed.
Print Assumptions seq_save_properties.
End AguaLAbiSequentialRegions.
