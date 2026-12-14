(** At loop head the last of the four stores to local 5 supplies the
    first index. On each successful comparison, ADD at offset 135 writes
    the next index into that slot and SUB at 141 consumes one fuel unit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames
  X64MemoryOwnership X64CheckAPinBytes X64PinFrame X64CheckAPinStart
  AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalSeparation
  AguaLPhysicalMemoryFrame AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame
  AguaLPhysicalCallPush.
Import X64Words X64 X64Memory X64MemoryFrames X64Frames
  X64MemoryOwnership X64CheckAPinBytes X64PinFrame X64CheckAPinStart
  AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalSeparation
  AguaLPhysicalMemoryFrame AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame
  AguaLPhysicalCallPush.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64PinLoopFrame.

Record LoopFrame G m d i : Prop := {
  loop_bounds : FrameBounds G d 7;
  loop_memory : MemRel G m (dmem d);
  loop_table : U (regs d R15) = Z.of_nat (tableAddress G);
  loop_remaining : U (regs d R14) = 4611686018427387899 - Z.of_nat i;
  loop_index : load 8 (dmem d) (offset (regs d RSP) 40) = Some (Z.of_nat i);
  loop_room : CallRoom G d
}.

Lemma pin_loop_transport G m d e i :
  LoopFrame G m d i -> dmem e = dmem d -> regs e RSP = regs d RSP ->
  regs e R15 = regs d R15 -> regs e R14 = regs d R14 -> LoopFrame G m e i.
Proof.
  intros [Bounds Memory Table Fuel Index Room] Mem Stack Base Counter. constructor.
  - unfold FrameBounds, frameTop. rewrite Stack. exact Bounds.
  - rewrite Mem. exact Memory.
  - rewrite Base. exact Table.
  - rewrite Counter. exact Fuel.
  - rewrite Mem, Stack. exact Index.
  - unfold CallRoom. rewrite Stack. exact Room.
Qed.

Lemma pin_write_index d v :
  load 8 (dmem (pinWrite d 40 v)) (offset (regs (pinWrite d 40 v) RSP) 40) = Some (U v).
Proof. exact (@load_store_word (dmem d) (offset (regs d RSP) 40) v). Qed.

Lemma pin_last_zero d sz :
  let t := pinCompared (pinWrite d 40 (W 0)) sz in
  load 8 (dmem t) (offset (regs t RSP) 40) = Some (Z.of_nat 0).
Proof.
  intro t. unfold t, pinCompared. cbn [dmem regs setFlags].
  rewrite pin_write_index. reflexivity.
Qed.

Lemma pin_loop_init G m d sz :
  PinFrame G m (pinCompared (pinInit d) sz) ->
  CallRoom G d ->
  LoopFrame G m (pinCompared (pinInit d) sz) 0.
Proof.
  intros [Bounds Memory Table Fuel] Room. constructor.
  - exact Bounds.
  - exact Memory.
  - exact Table.
  - exact Fuel.
  - pose (d1 := pinWrite d 16 (regs d RAX)).
    pose (d2 := pinWrite d1 40 (W 0)).
    pose (d3 := pinWrite d2 40 (W 0)).
    pose (d4 := pinWrite d3 40 (W 0)).
    exact (pin_last_zero d4 sz).
  - exact Room.
Qed.

(** The exit path also uses this frame, for its store to local 2. *)
Lemma pin_loop_region G m d i j :
  LayoutOk G -> LoopFrame G m d i -> (j+8 <= 56)%nat ->
  StackAddresses G (region (offset (regs d RSP) j) 8).
Proof.
  intros Layout Frame Fit q [k [K Eq]]. subst q. rewrite offset_add.
  pose proof (loop_bounds G m d i Frame) as Bounds.
  rewrite (@frame_offset_coordinate G d 7 (j+k) Layout Bounds ltac:(lia)).
  exact (@frame_byte_stack G d 7 (j+k) Bounds ltac:(lia)).
Qed.

Lemma pin_loop_owned G m d i j :
  LayoutOk G -> LoopFrame G m d i -> (j+8 <= 56)%nat ->
  exists old, load 8 (dmem d) (offset (regs d RSP) j) = Some old.
Proof.
  intros Layout Frame Fit. apply load_owned. intros k K.
  rewrite <- (address_coordinate (offset (offset (regs d RSP) j) k)).
  apply (mem_stack (loop_memory _ _ _ _ Frame)).
  apply (pin_loop_region G m d i j Layout Frame Fit).
  exists k. split; [exact K|reflexivity].
Qed.

Lemma pin_loop_store b G m d i j w :
  LayoutOk G -> PinOffStack b G -> LoopFrame G m d i -> PinImage b (dmem d) ->
  (j+8 <= 56)%nat ->
  MemRel G m (dmem (pinWrite d j w)) /\ PinImage b (dmem (pinWrite d j w)).
Proof.
  intros Layout Apart Frame Image Fit.
  pose proof (pin_loop_region G m d i j Layout Frame Fit) as Region. split.
  - unfold pinWrite.
    eapply physical_memory_frame with (d:=d) (A:=region (offset (regs d RSP) j) 8).
    + exact Layout.
    + exact (loop_memory _ _ _ _ Frame).
    + exact Region.
    + apply frame_store.
    + apply store_ownership.
  - intros p x Cell. cbn [pinWrite dmem setMem]. rewrite store_word_frame.
    + apply Image. exact Cell.
    + intros k K Same. apply (Apart p).
      * change (p < List.length (map B checkAPinBytes))%nat.
        apply nth_error_Some. rewrite Cell. discriminate.
      * apply Region. exists k. split; assumption.
Qed.

Definition pinIncrement d i :=
  let w := W (Z.of_nat i) in
  let v := add (W 1) w in
  pinWrite (setFlags d (addFlags (W 1) w v)) 40 v.

(** Only the eight bytes of local 5 can change during any number of
    comparisons. This also preserves future code and caller stack slots. *)
Definition PinKeeps d e :=
  regs e RSP = regs d RSP /\
  forall q, ~ region (offset (regs d RSP) 40) 8 q -> dmem e q = dmem d q.

Lemma keeps_refl d : PinKeeps d d.
Proof. split; reflexivity. Qed.

Lemma keeps_trans d e t : PinKeeps d e -> PinKeeps e t -> PinKeeps d t.
Proof.
  intros [SP Mem] [SP' Mem']. split; [now rewrite SP'|].
  intros q Outside. rewrite Mem'; [exact (Mem q Outside)|now rewrite SP].
Qed.

Lemma increment_keeps d i : PinKeeps d (burned (pinIncrement d i)).
Proof.
  split.
  - rewrite burned_frame by discriminate. reflexivity.
  - intros q Apart. rewrite burned_memory. unfold pinIncrement, pinWrite.
    cbn [setMem setFlags dmem regs]. apply store_word_frame.
    intros j J Eq. apply Apart. exists j. split; assumption.
Qed.

Lemma pin_iteration_bound i : (i < 21375)%nat -> Z.of_nat i < 21375.
Proof.
  intro H. apply Nat2Z.inj_lt in H.
  assert (Size : Z.of_nat 21375 = 21375) by (vm_compute; reflexivity).
  rewrite Size in H. exact H.
Qed.

Lemma pin_increment_value i : (i < 21375)%nat ->
  U (add (W 1) (W (Z.of_nat i))) = Z.of_nat (Datatypes.S i).
Proof.
  intro Bound. pose proof (pin_iteration_bound i Bound) as Small. clear Bound.
  rewrite add_unsigned, Nat2Z.inj_succ. change (U (W 1)) with 1.
  rewrite U_W. unfold wordModulus.
  rewrite (Z.mod_small (Z.of_nat i)) by lia. rewrite Z.mod_small by lia. lia.
Qed.

Lemma pin_increment_fuel G m d i :
  (i < 21375)%nat -> LoopFrame G m d i -> 0 < U (regs (pinIncrement d i) R14).
Proof.
  intros Bound Frame. change (0 < U (regs d R14)).
  rewrite (loop_remaining _ _ _ _ Frame). apply pin_iteration_bound in Bound. lia.
Qed.

Lemma pin_increment_index d i : (i < 21375)%nat ->
  load 8 (dmem (pinIncrement d i)) (offset (regs (pinIncrement d i) RSP) 40) =
    Some (Z.of_nat (Datatypes.S i)).
Proof.
  intro Bound. rewrite <- (pin_increment_value i Bound).
  unfold pinIncrement. apply pin_write_index.
Qed.

Theorem pin_loop_increment b G m d i :
  LayoutOk G -> PinOffStack b G -> (i < 21375)%nat ->
  LoopFrame G m d i -> PinImage b (dmem d) ->
  LoopFrame G m (burned (pinIncrement d i)) (Datatypes.S i) /\
  PinImage b (dmem (burned (pinIncrement d i))).
Proof.
  intros Layout Apart Bound Frame Image.
  destruct (pin_loop_store b G m d i 40 (add (W 1) (W (Z.of_nat i)))
    Layout Apart Frame Image ltac:(lia)) as [Memory Code].
  split; [constructor|exact Code].
  - unfold FrameBounds, frameTop. rewrite burned_frame by discriminate.
    exact (loop_bounds _ _ _ _ Frame).
  - exact Memory.
  - rewrite burned_frame by discriminate. exact (loop_table _ _ _ _ Frame).
  - rewrite burned_positive_value by exact (pin_increment_fuel G m d i Bound Frame).
    change (U (regs d R14) - 1 = 4611686018427387899 - Z.of_nat (Datatypes.S i)).
    rewrite (loop_remaining _ _ _ _ Frame), Nat2Z.inj_succ. clear Bound. lia.
  - rewrite burned_memory, burned_frame by discriminate.
    exact (pin_increment_index d i Bound).
  - unfold CallRoom. rewrite burned_frame by discriminate.
    exact (loop_room _ _ _ _ Frame).
Qed.

End X64PinLoopFrame.
Print Assumptions X64PinLoopFrame.pin_loop_init.
Print Assumptions X64PinLoopFrame.pin_loop_transport.
Print Assumptions X64PinLoopFrame.pin_loop_owned.
Print Assumptions X64PinLoopFrame.pin_loop_store.
Print Assumptions X64PinLoopFrame.pin_loop_increment.
