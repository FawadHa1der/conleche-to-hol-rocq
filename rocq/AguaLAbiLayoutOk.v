(** Construct the compiler's full physical-layout invariant from the actual
    ABI table check and caller geometry. No compiler simulation premise is
    required here. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLTable AguaLTableFacts AguaLPhysicalLayout
  AguaLAbiLayout AguaLAbiGeometry AguaLAbiRelative AguaLAbiArraySlots AguaLAbiSeparation AguaLAbiArrayBounds.
Import X64Words AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLAbiLayout AguaLAbiGeometry
  AguaLAbiRelative AguaLAbiArraySlots AguaLAbiSeparation AguaLAbiArrayBounds.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLAbiLayoutOk.
Local Opaque Nat.pow abiSlot abiStack abiWords.
Theorem abi_layout_correct t base regionLength input inputLength pins pinLength : abiTabOk t=true ->
  AbiGeom t base regionLength input inputLength pins pinLength ->
  LayoutOk (abiLayout t base input inputLength pins pinLength).
Proof.
  intros Check Geometry; pose proof Geometry as GeometryCopy.
  destruct GeometryCopy as [Need Region Input Pins SepInput SepPins SepBuffers].
  destruct (@abi_table_checked t Check) as [NB [TableSize _]].
  pose proof (@abi_slots_at_least_two t Check) as Slots.
  pose proof abi_table_half_slot as Half; pose proof abi_stack_within_slot as StackSize.
  pose proof (@abi_table_size t base input inputLength pins pinLength) as TableEnd.
  assert (TwoSlots:2*abiSlot<=regionLength) by (unfold abiNeed in Need; nia).
  constructor.
  - lia.
  - cbn [abiLayout stackHigh]; lia.
  - cbn [abiLayout stackLow stackHigh]; lia.
  - intros p Bound; cbn [abiLayout layoutTable] in Bound |- *.
    exact (@abi_array_endpoint t base regionLength input inputLength pins pinLength p Check Geometry Bound).
  - intros x AtTable AtStack; unfold InTable in AtTable; unfold InStack in AtStack.
    cbn [abiLayout tableAddress stackLow stackHigh] in *; lia.
  - intros x AtTable; exact (@abi_table_array_disjoint t base regionLength input inputLength pins pinLength x Check Geometry AtTable).
  - intros x AtStack; exact (@abi_stack_array_disjoint t base regionLength input inputLength pins pinLength x Check Geometry AtStack).
  - intros p P q Q Other x AtP; cbn [abiLayout layoutTable] in P,Q.
    exact (@abi_arrays_disjoint t base regionLength input inputLength pins pinLength p q x Check Geometry P Q Other AtP).
  - intros a Domain; cbn [abiLayout layoutTable] in Domain |- *.
    pose proof (@table_pos64_bounds t a Domain) as [Lower Upper].
    rewrite abi_layout_word_size by lia; rewrite (@table_wAt_pos64 t a Domain).
    exact (@abi_size_minimum t a Check).
  - intros a off Domain Relative; cbn [abiLayout layoutTable tableAddress] in Domain,Relative |- *.
    pose proof (@table_pos64_bounds t a Domain) as [Lower Upper].
    rewrite abi_layout_word_address by lia; unfold abiOff; rewrite (@table_wAt_pos64 t a Domain),Relative; reflexivity.
Qed.
Print Assumptions abi_layout_correct.
End AguaLAbiLayoutOk.
