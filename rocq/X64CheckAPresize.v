(** The generic presize footprint mentions every declared tier-zero
    word array. In the ABI layout every such array has a header word,
    including the table-relative 256-word control array. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Frames X64FullFrame X64CallHoare
  X64CheckAPinStart X64PresizeFrame X64PresizeReads X64PresizeState X64PresizeRun
  X64InternCallBytes X64NanonFindHead X64RomPairFrame X64CheckAOuter
  AguaL AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLPhysicalArrayRegions
  AguaLStackOwnership AguaLCompilerFuel AguaLAbiLayout AguaLAbiRelative AguaCheckerTable.
Import X64Words X64 X64Memory X64Frames X64FullFrame X64CallHoare
  X64CheckAPinStart X64PresizeFrame X64PresizeReads X64PresizeState X64PresizeRun
  X64InternCallBytes X64NanonFindHead X64RomPairFrame X64CheckAOuter
  AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLPhysicalArrayRegions
  AguaLStackOwnership AguaLCompilerFuel AguaLAbiLayout AguaLAbiRelative.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64CheckAPresize.

Lemma checker_sizes :
  nb checkerTable = 2%nat /\ min64 checkerTable (AguaL.tier0 1) = 256%nat.
Proof. vm_compute. split; reflexivity. Qed.

Local Opaque checkerTable abiWords Nat.pow load X64.store.
Definition HeaderSizes G := forall a, dom64 (layoutTable G) (AguaL.tier0 a) = true ->
  (0 < arraySize G (pos64 (layoutTable G) (AguaL.tier0 a)))%nat.

Lemma abi_headers base ip ni pp np :
  HeaderSizes (abiLayout checkerTable base ip ni pp np).
Proof.
  intros a Dom. rewrite abi_layout_table in Dom |- *.
  destruct checker_sizes as [NB Control].
  pose proof (@table_pos64_bounds _ _ Dom) as Bounds.
  rewrite abi_layout_word_size by lia. rewrite (@table_wAt_pos64 _ _ Dom).
  unfold abiSz. destruct (tbl64 checkerTable (AguaL.tier0 a)) as [c|] eqn:Relative.
  - pose proof (@relative_arrays_unique _ _ _ _ _ Relative (proj2 control_slot)) as Eq.
    rewrite Eq, Control. lia.
  - pose proof abi_words_value. lia.
Qed.

Lemma headers_apart G q :
  LayoutOk G -> HeaderSizes G -> InStack G (Z.to_nat (U q)) ->
  forall a len base, PresizeSlot G a len base -> ~ region (headerBase G a) 8 q.
Proof.
  intros Layout Sizes Stack a len base Slot Written.
  pose proof (slot_dom _ _ _ _ Slot) as Dom.
  destruct (@table_pos64_bounds _ _ Dom) as [Lo Hi].
  pose proof (@word_write_addresses G _ 0 Layout Lo Hi (Sizes a Dom)) as Cell.
  rewrite Nat.mul_0_r,Nat.add_0_r in Cell.
  apply (@layout_stack_array G Layout _ Stack).
  exists (pos64 (layoutTable G) (AguaL.tier0 a)). split; [exact Hi|exact (Cell q Written)].
Qed.

Lemma after_presize b G m origin t :
  LayoutOk G -> StackSize G -> HeaderSizes G ->
  Slots b G origin -> Distance G origin = 1073741752 ->
  PresizeResult b G m origin t ->
  Slots b G (machine t) /\ Distance G (machine t) = 1073741760.
Proof.
  intros Layout Size Headers Old Space Post.
  unfold Distance in Space |- *. split.
  - refine (bytes b G origin (machine t) Layout Size Old _).
    intros q Stack Above. apply (result_frame _ _ _ _ _ Post). right. split.
    + apply below_at. rewrite subtract_small by lia. lia.
    + exact (headers_apart G q Layout Headers Stack).
  - rewrite (result_sp _ _ _ _ _ Post), add_unsigned. change (U (W 8)) with 8.
    pose proof (layout_stack_end Layout). unfold StackSize in Size.
    rewrite Z.mod_small by lia. lia.
Qed.

Lemma after_intern b G m d u :
  LayoutOk G -> StackSize G -> Slots b G d -> Distance G d = 1073741760 ->
  AtIntern b G m d u -> Slots b G (machine u).
Proof.
  intros Layout Size Old Space At. unfold Distance in Space.
  rewrite (intern_exact _ _ _ _ _ At). unfold internState.
  refine (cells b G d _ Layout Size Old _). intros q _ Wd.
  rewrite (full_memory (call_effects (burned (internSpill d)) (afterInternCall b))).
  - rewrite burned_memory. unfold internSpill. apply pin_write_outside.
    exact (between G (regs d RSP) 16 q ltac:(lia) ltac:(lia) Layout Size Wd).
  - apply below_word. change (U (sub (regs d RSP) (W 8)) + 8 <= U q).
    rewrite subtract_small by lia. unfold Watched in Wd. lia.
Qed.

End X64CheckAPresize.
