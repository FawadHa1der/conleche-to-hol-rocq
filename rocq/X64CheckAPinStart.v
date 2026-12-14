(** First seven steps after ca_f_cap_check, followed by the JMP to
    ca_error for a short pin buffer. All four stores to slot 5 execute.
    The length in the comparison is read from the updated memory. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith
  micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64Frames X64FullFrame X64MemoryOwnership X64SetupStoreBytes X64CheckACapBytes
  X64CheckAPinBytes X64PinFrame AguaL AguaLTable AguaLTableFacts AguaLCompilerLeaf
  AguaLHeapView AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalSeparation AguaLProtectedMemory AguaLAbiInitialHeap AguaLCheckLoadedCapacity AguaCheckerTable.
Import ListNotations X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64Frames X64FullFrame X64MemoryOwnership X64SetupStoreBytes X64CheckACapBytes
  X64CheckAPinBytes X64PinFrame AguaLTable AguaLTableFacts AguaLCompilerLeaf
  AguaLHeapView AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalSeparation AguaLProtectedMemory AguaLAbiInitialHeap AguaLCheckLoadedCapacity.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64CheckAPinStart.

Lemma pins_location :
  dom8 checkerTable pinsArray = true /\ len8 checkerTable pinsArray = 1488 /\
  base8 checkerTable pinsArray = 24.
Proof. vm_compute. repeat split; reflexivity. Qed.
Lemma loaded_pins input pins : AguaL.bytes (loaded input pins) pinsArray = pins.
Proof. apply initial_heap_bytes_pins. Qed.
Local Opaque loaded checkerTable.

Lemma pin_length G input pins d :
  layoutTable G = checkerTable -> PinFrame G (loaded input pins) d ->
  load 8 (dmem d) (addr d (slot R15 1488)) = Some (U (address (List.length pins))).
Proof.
  intros Table Frame. pose proof (pin_memory _ _ _ Frame) as M.
  destruct pins_location as [Dom [Len Base]]. rewrite <- Table in Dom, Len.
  change (load 8 (dmem d) (descriptor d 1488) = Some (U (address (List.length pins)))).
  rewrite (@descriptor_table_cell G d 1488 (pin_table _ _ _ Frame)), <- Len.
  pose proof (mem_size8 M pinsArray Dom) as Size. rewrite loaded_pins in Size.
  rewrite Size. apply (mem_length M).
  pose proof (@table_pos8_bounds _ _ Dom). lia.
Qed.

Definition PinOffStack b G :=
  forall i, (i < 177)%nat -> ~ InStack G (Z.to_nat (U (pinOffset b i))).
Definition pinWrite d i w :=
  setMem d (store 8 (dmem d) (offset (regs d RSP) i) (U w)).
Definition pinInit d :=
  let d1 := pinWrite d 16 (regs d RAX) in
  let d2 := pinWrite d1 40 (W 0) in
  let d3 := pinWrite d2 40 (W 0) in
  let d4 := pinWrite d3 40 (W 0) in
  pinWrite d4 40 (W 0).

Lemma pin_written b G m d i w :
  LayoutOk G -> PinOffStack b G -> (i+8 <= 56)%nat ->
  PinFrame G m d -> PinImage b (dmem d) ->
  PinFrame G m (pinWrite d i w) /\ PinImage b (dmem (pinWrite d i w)).
Proof.
  intros Layout Apart Bound Frame Image. split.
  - apply pin_store_frame; assumption.
  - intros j x Cell. cbn [pinWrite dmem setMem]. rewrite store_word_frame.
    + apply Image. exact Cell.
    + intros k K Same. apply (Apart j).
      * change (j < List.length (map B checkAPinBytes))%nat.
        apply nth_error_Some. rewrite Cell. discriminate.
      * apply (pin_slot_region G m d i Layout Frame Bound). exists k. split; assumption.
Qed.

Lemma pin_sp_address d i :
  addr d (slot RSP (Z.of_nat i)) = offset (regs d RSP) i.
Proof. unfold addr, slot, offset. cbn [base displacement index]. rewrite Z.add_0_r. reflexivity. Qed.

Lemma pin_sp16 d : addr d (slot RSP 16) = offset (regs d RSP) 16.
Proof. exact (pin_sp_address d 16). Qed.
Lemma pin_sp40 d : addr d (slot RSP 40) = offset (regs d RSP) 40.
Proof. exact (pin_sp_address d 40). Qed.

(** The next instruction sees the result of the preceding write. *)
Lemma pin_stores b G m d n Q :
  LayoutOk G -> PinOffStack b G -> PinFrame G m d -> PinImage b (dmem d) ->
  (PinFrame G m (pinInit d) -> PinImage b (dmem (pinInit d)) ->
    pinRun b n Q (State (pinInit d) (pinOffset b 41))) ->
  pinRun b (5+n) Q (State d (afterCapCall b)).
Proof.
  intros Layout Apart F0 I0 Next. rewrite <- pin_start.
  eapply (pin_step b _ _ _ _ _ _ (pin_op_0 b)); [exact I0|].
  cbn [interp readOp]. rewrite readReg64. cbn [writeRM]. rewrite pin_sp16.
  apply writeMem_wp. split; [exact (pin_owned G m d 16 Layout F0 ltac:(lia))|].
  pose (d1 := pinWrite d 16 (regs d RAX)).
  destruct (pin_written b G m d 16 (regs d RAX) Layout Apart ltac:(lia) F0 I0) as [F1 I1].
  eapply (pin_step b _ _ d1 _ _ _ (pin_op_5 b)); [exact I1|].
  cbn [interp readOp writeRM]. rewrite pin_sp40.
  apply writeMem_wp. split; [exact (pin_owned G m d1 40 Layout F1 ltac:(lia))|].
  pose (d2 := pinWrite d1 40 (W 0)).
  destruct (pin_written b G m d1 40 (W 0) Layout Apart ltac:(lia) F1 I1) as [F2 I2].
  eapply (pin_step b _ _ d2 _ _ _ (pin_op_14 b)); [exact I2|].
  cbn [interp readOp writeRM]. rewrite pin_sp40.
  apply writeMem_wp. split; [exact (pin_owned G m d2 40 Layout F2 ltac:(lia))|].
  pose (d3 := pinWrite d2 40 (W 0)).
  destruct (pin_written b G m d2 40 (W 0) Layout Apart ltac:(lia) F2 I2) as [F3 I3].
  eapply (pin_step b _ _ d3 _ _ _ (pin_op_23 b)); [exact I3|].
  cbn [interp readOp writeRM]. rewrite pin_sp40.
  apply writeMem_wp. split; [exact (pin_owned G m d3 40 Layout F3 ltac:(lia))|].
  pose (d4 := pinWrite d3 40 (W 0)).
  destruct (pin_written b G m d3 40 (W 0) Layout Apart ltac:(lia) F3 I3) as [F4 I4].
  eapply (pin_step b _ _ d4 _ _ _ (pin_op_32 b)); [exact I4|].
  cbn [interp readOp writeRM]. rewrite pin_sp40.
  apply writeMem_wp. split; [exact (pin_owned G m d4 40 Layout F4 ltac:(lia))|].
  pose (d5 := pinWrite d4 40 (W 0)).
  destruct (pin_written b G m d4 40 (W 0) Layout Apart ltac:(lia) F4 I4) as [F5 I5].
  exact (Next F5 I5).
Qed.

Definition pinCompared d size :=
  let a := address size in
  setFlags d (subFlags a (W 21375) (sub a (W 21375))).

Lemma pin_compare_path b G input pins init (Q:state -> Prop) :
  layoutTable G = checkerTable ->
  Z.of_nat (List.length pins) < wordModulus ->
  PinFrame G (loaded input pins) init -> PinImage b (dmem init) ->
  (let t := pinCompared init (List.length pins) in
   PinFrame G (loaded input pins) t -> PinImage b (dmem t) ->
   Q (State t (if Z.of_nat (List.length pins) <? 21375 then pinErrorPC b else pinOffset b 61))) ->
  pinRun b (if Z.of_nat (List.length pins) <? 21375 then 3%nat else 2%nat) Q
    (State init (pinOffset b 41)).
Proof.
  intros Table Size Written Bytes Next.
  pose (t := pinCompared init (List.length pins)).
  assert (Keep : PinFrame G (loaded input pins) t).
  { destruct Written. constructor; assumption. }
  specialize (Next Keep Bytes).
  assert (Flag : test CAE (status t) = negb (Z.of_nat (List.length pins) <? 21375)).
  { unfold t,pinCompared. cbn [status setFlags]. rewrite cmp_unsigned_above_equal.
    rewrite address_value by exact Size. reflexivity. }
  pose proof (pin_length G input pins _ Table Written) as Read.
  destruct (Z.of_nat (List.length pins) <? 21375) eqn:Short.
  all: eapply (pin_step b _ _ _ _ _ _ (pin_op_41 b)); [exact Bytes|].
  all: cbn [interp readRM]; apply readMem_wp; exists (U (address (List.length pins)));
    split; [exact Read|rewrite W_U; cbn [readOp All]].
  all: eapply (pin_step b _ _ t _ _ _ (pin_op_52 b)); [exact Bytes|].
  all: cbn [interp]; rewrite Flag; cbn [negb All].
  - eapply (pin_step b _ _ t _ _ _ (pin_op_54 b)); [exact Bytes|exact Next].
  - exact Next.
Qed.

Theorem pin_start_path b G input pins d (Q:state -> Prop) :
  LayoutOk G -> layoutTable G = checkerTable ->
  Z.of_nat (List.length pins) < wordModulus ->
  PinOffStack b G -> PinFrame G (loaded input pins) d -> PinImage b (dmem d) ->
  (let t := pinCompared (pinInit d) (List.length pins) in
   PinFrame G (loaded input pins) t -> PinImage b (dmem t) ->
   Q (State t (if Z.of_nat (List.length pins) <? 21375 then pinErrorPC b else pinOffset b 61))) ->
  pinRun b (if Z.of_nat (List.length pins) <? 21375 then 8%nat else 7%nat) Q
    (State d (afterCapCall b)).
Proof.
  intros Layout Table Size Apart Frame Image Next.
  replace (if Z.of_nat (List.length pins) <? 21375 then 8%nat else 7%nat) with
    (5 + (if (Z.of_nat (List.length pins) <? 21375)%Z then 3 else 2))%nat
    by (destruct (Z.of_nat (List.length pins) <? 21375); reflexivity).
  eapply pin_stores; [exact Layout|exact Apart|exact Frame|exact Image|].
  intros Written Bytes.
  exact (pin_compare_path b G input pins (pinInit d) Q Table Size Written Bytes Next).
Qed.
End X64CheckAPinStart.
Print Assumptions X64CheckAPinStart.pin_start_path.
