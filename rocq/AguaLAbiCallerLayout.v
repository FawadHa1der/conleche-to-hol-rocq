(** Derive the compiler's external caller-stack and table-save separation
    from the actual ABI call regions, including the relative table array. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaLTable AguaLPhysicalLayout
  AguaLAbiLayout AguaLAbiGeometry AguaLAbiArraySlots AguaLAbiArrayBounds AguaLAbiSeparation AguaLAbiRegionMemory AguaLAbiCall.
Import ListNotations X64Words X64 AguaLTable AguaLPhysicalLayout
  AguaLAbiLayout AguaLAbiGeometry AguaLAbiArraySlots AguaLAbiArrayBounds AguaLAbiSeparation AguaLAbiRegionMemory AguaLAbiCall.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLAbiCallerLayout.
Local Opaque Nat.pow abiSlot abiStack abiWords abiNeed.
Theorem abi_caller_separation t base size inputPointer pinPointer sp input pins target d x :
  abiTabOk t=true -> AbiCall base size inputPointer pinPointer sp input pins target d -> abiNeed t<=size ->
  sp-24<=x<sp+8 ->
  ~InStack (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins)) x /\
  ~InArrays (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins)) x /\
  ~InTable (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins)) x.
Proof.
  intros Check Call Need X; pose proof (abi_call_geometry t _ _ _ _ _ _ _ _ _ Call Need) as Geometry.
  destruct (call_caller Call X) as [Owned [Region [Input Pins]]].
  split.
  - intro Stack; pose proof (@abi_stack_region t base size inputPointer (List.length input) pinPointer (List.length pins) x Check Geometry Stack); lia.
  - split.
    + intros [p [Bound Array]].
      destruct (@abi_array_locations t base inputPointer (List.length input) pinPointer (List.length pins) p x Check Bound Array)
        as [[Zero InInput]|[[One InPins]|[Lower Word]]]; [exact (Input InInput)|exact (Pins InPins)|].
      pose proof (@abi_word_inside_region t base size inputPointer (List.length input) pinPointer (List.length pins) p x Check Geometry Lower Bound Word); lia.
    + intro Table; pose proof (@abi_table_region t base size inputPointer (List.length input) pinPointer (List.length pins) x Check Geometry Table); lia.
Qed.
Lemma abi_table_start_bound t base input n pins np : base<=tableEnd (abiLayout t base input n pins np).
Proof. unfold tableEnd,globalStart,resultStart,descriptorEnd,abiLayout; cbn [tableAddress layoutTable entryArguments]; lia. Qed.
Theorem abi_save_inside t base size input n pins np x : abiTabOk t=true -> AbiGeom t base size input n pins np ->
  tableEnd (abiLayout t base input n pins np)<=x<tableEnd (abiLayout t base input n pins np)+32 ->
  base<=x<base+size.
Proof.
  intros Check Geometry X; pose proof (abi_table_start_bound t base input n pins np).
  pose proof (abi_table_size t base input n pins np); pose proof (@abi_table_region_bound t base size input n pins np Check Geometry); lia.
Qed.
Theorem abi_save_separation t base size input n pins np x : abiTabOk t=true -> AbiGeom t base size input n pins np ->
  tableEnd (abiLayout t base input n pins np)<=x<tableEnd (abiLayout t base input n pins np)+32 ->
  ~InStack (abiLayout t base input n pins np) x /\ ~InArrays (abiLayout t base input n pins np) x.
Proof.
  intros Check Geometry X; pose proof (abi_table_size t base input n pins np) as End.
  pose proof (abi_save_inside t base size input n pins np x Check Geometry X) as Region.
  destruct (@abi_table_checked t Check) as [NB [Size _]]; pose proof abi_table_half_slot as Half.
  split.
  - unfold InStack; cbn [abiLayout stackLow stackHigh]; lia.
  - intros [p [Bound Array]].
    destruct (@abi_array_locations t base input n pins np p x Check Bound Array)
      as [[Zero Input]|[[One Pins]|[Lower Word]]].
    + pose proof (abi_geom_input_region _ _ _ _ _ _ _ Geometry x Input); lia.
    + pose proof (abi_geom_pins_region _ _ _ _ _ _ _ Geometry x Pins); lia.
    + pose proof (@abi_word_region t base input n pins np p x Check Lower Bound Word); lia.
Qed.
Theorem abi_save_caller_separation t base size inputPointer pinPointer sp input pins target d x :
  abiTabOk t=true -> AbiCall base size inputPointer pinPointer sp input pins target d -> abiNeed t<=size ->
  tableEnd (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins))<=x<
    tableEnd (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins))+32 ->
  x<sp-24 \/ sp+8<=x.
Proof.
  intros Check Call Need X; pose proof (abi_call_geometry t _ _ _ _ _ _ _ _ _ Call Need) as Geometry.
  pose proof (abi_save_inside t base size inputPointer (List.length input) pinPointer (List.length pins) x Check Geometry X) as Region.
  destruct (Nat.lt_ge_cases x (sp-24)); [auto|right].
  destruct (Nat.le_gt_cases (sp+8) x); [assumption|].
  destruct (call_caller Call (x:=x) ltac:(lia)) as [_ [Apart _]]; lia.
Qed.
Print Assumptions abi_save_separation.
End AguaLAbiCallerLayout.
