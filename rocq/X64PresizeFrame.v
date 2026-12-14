(** The last pin comparison leads to a second CALL at the same stack
    address as cap_check. From RET to this CALL only the two check_a
    slots and the return word can change. Recover the input descriptor
    from the resulting physical memory and bound the five new locals. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames
  X64FullFrame X64CallHoare X64CheckModeEntry X64CheckACapBytes X64CheckACapInput
  X64CapEpilogue X64PinFrame X64CheckAPinStart X64PinLoopFrame X64PinLoopExit
  X64DriverPinStart AguaL AguaLTable AguaLTableFacts AguaLCompilerLeaf AguaLCompilerFuel
  AguaLHeapView AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames
  AguaLStackOwnership AguaLPhysicalCallPush AguaLAbiInitialHeap AguaLCheckLoadedCapacity
  AguaCheckerTable.
Import X64Words X64 X64Memory X64MemoryFrames X64Frames X64FullFrame X64CallHoare
  X64CheckModeEntry X64CheckACapBytes X64CheckACapInput X64CapEpilogue X64PinFrame
  X64CheckAPinStart X64PinLoopFrame X64PinLoopExit X64DriverPinStart AguaLTable
  AguaLTableFacts AguaLCompilerLeaf AguaLCompilerFuel AguaLHeapView AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLPhysicalTableState AguaLProtectedMemory AguaLStatementPost
  AguaLPhysicalFrame AguaLStackFrames AguaLStackOwnership AguaLPhysicalCallPush
  AguaLAbiInitialHeap AguaLCheckLoadedCapacity.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64PresizeFrame.

Definition presizeReserved d :=
  let old := regs d RSP in
  setReg (setFlags d (subFlags old (W 40) (sub old (W 40)))) RSP (sub old (W 40)).

Lemma input_location :
  dom8 checkerTable inputArray = true /\ len8 checkerTable inputArray = 1480.
Proof. vm_compute. split; reflexivity. Qed.

Lemma loaded_input input pins : AguaL.bytes (loaded input pins) inputArray = input.
Proof. apply initial_heap_bytes_input. Qed.
Local Opaque loaded checkerTable.

Lemma presize_input_length G input pins d :
  layoutTable G = checkerTable -> MemRel G (loaded input pins) (dmem d) ->
  U (regs d R15) = Z.of_nat (tableAddress G) ->
  load 8 (dmem d) (addr d (slot R15 1480)) = Some (U (address (List.length input))).
Proof.
  intros Table M Base.
  destruct input_location as [Dom Len]. rewrite <- Table in Dom, Len.
  change (load 8 (dmem d) (descriptor d 1480) = Some (U (address (List.length input)))).
  rewrite (@descriptor_table_cell G d 1480 Base), <- Len.
  pose proof (mem_size8 M inputArray Dom) as Size. rewrite loaded_input in Size.
  rewrite Size. apply (mem_length M).
  pose proof (@table_pos8_bounds _ _ Dom). lia.
Qed.

Lemma presize_locals_bounds G d :
  FrameBounds G d 0 -> Z.of_nat (stackLow G) + 48 <= U (regs d RSP) ->
  FrameBounds G (presizeReserved d) 5 /\ CallRoom G (presizeReserved d).
Proof.
  intros Bounds Space.
  assert (New : U (regs (presizeReserved d) RSP) = U (regs d RSP) - 40).
  { change (U (sub (regs d RSP) (W 40)) = U (regs d RSP) - 40).
    apply subtract_small. lia. }
  unfold FrameBounds, frameTop in Bounds. unfold FrameBounds, frameTop, CallRoom.
  rewrite New. lia.
Qed.

Lemma pin_write_outside d i w q :
  ~ region (offset (regs d RSP) i) 8 q -> dmem (pinWrite d i w) q = dmem d q.
Proof.
  intro Apart. apply (frame_memory (frame_store 8 d (offset (regs d RSP) i) (U w))).
  exact Apart.
Qed.

Lemma pin_compared_memory d n : dmem (pinCompared d n) = dmem d.
Proof. reflexivity. Qed.
Lemma pin_created_sp d n : regs (pinCompared (pinInit d) n) RSP = regs d RSP.
Proof. reflexivity. Qed.
Lemma pin_store_sp d i w : regs (pinWrite d i w) RSP = regs d RSP.
Proof. reflexivity. Qed.
Local Opaque pinWrite.
Lemma pin_init_outside d n q :
  ~ region (offset (regs d RSP) 16) 8 q ->
  ~ region (offset (regs d RSP) 40) 8 q ->
  dmem (pinCompared (pinInit d) n) q = dmem d q.
Proof.
  intros A B. rewrite pin_compared_memory. unfold pinInit. cbn zeta.
  repeat rewrite pin_write_outside by (repeat rewrite pin_store_sp; assumption).
  reflexivity.
Qed.
Local Transparent pinWrite.

Lemma presize_state_stack b d : regs (presizeState b d) RSP = callSP d.
Proof.
  unfold presizeState. rewrite call_stack. unfold callSP.
  rewrite burned_frame by discriminate. reflexivity.
Qed.

Lemma presize_state_outside b d q :
  ~ region (callSP d) 8 q -> ~ region (offset (regs d RSP) 16) 8 q ->
  dmem (presizeState b d) q = dmem d q.
Proof.
  intros Push Spill. unfold presizeState.
  rewrite (full_memory (call_effects (burned (pinSpill d)) (afterPresizeCall b))).
  - rewrite burned_memory. exact (pin_write_outside (finalTest d) 16 (W 0) q Spill).
  - unfold callSP. rewrite burned_frame by discriminate. exact Push.
Qed.

(** Keep the footprint precise even when the loop runs to its last index. *)
Lemma presize_pin_effects b G m returned origin s n :
  origin = pinCompared (pinInit returned) n ->
  ReachedPresize b G m origin s ->
  regs (machine s) RSP = callSP returned /\
  forall q, ~ region (callSP returned) 8 q ->
    ~ region (offset (regs returned RSP) 16) 8 q ->
    ~ region (offset (regs returned RSP) 40) 8 q ->
    dmem (machine s) q = dmem returned q.
Proof.
  intros Init [_ [d [[Stack Keep] End]]].
  rewrite Init, pin_created_sp in Stack. rewrite Init, pin_created_sp in Keep.
  rewrite End. split.
  - rewrite presize_state_stack. unfold callSP. now rewrite Stack.
  - intros q Push Spill Index. rewrite presize_state_outside.
    + rewrite (Keep q Index). exact (pin_init_outside returned n q Spill Index).
    + unfold callSP. rewrite Stack. exact Push.
    + rewrite Stack. exact Spill.
Qed.

Record PresizeEntry b G input pins returned s : Prop := {
  pe_at : AtPresize b G (loaded input pins) s;
  pe_distance : U (regs (machine s) RSP) - Z.of_nat (stackLow G) = 1073741752;
  pe_keep : forall q, ~ InStack G (Z.to_nat (U q)) -> dmem (machine s) q = dmem returned q;
  pe_length : load 8 (dmem (presizeReserved (machine s)))
    (addr (presizeReserved (machine s)) (slot R15 1480)) =
      Some (U (address (List.length input)));
  pe_bounds : FrameBounds G (presizeReserved (machine s)) 5;
  pe_room : CallRoom G (presizeReserved (machine s))
}.

Theorem presize_entry_frame b G sp ready input pins before initial start returned out s :
  let m := loaded input pins in
  LayoutOk G -> layoutTable G = checkerTable ->
  AtCheckA b G sp ready m before initial ->
  AtCapCheck b G m (machine initial) start ->
  CapReturned (machine start) (afterCapCall b) returned ->
  PinOutcome b G input pins initial returned out ->
  ReachedPresize b G m (machine out) s ->
  PresizeEntry b G input pins (machine returned) s.
Proof.
  intros m Layout Table Entry Cap Return [_ [Init _]] Reached.
  pose proof (proj1 Reached) as At.
  destruct (presize_pin_effects b G m (machine returned) (machine out) s
    (List.length pins) Init Reached) as [Stack Keep].
  pose proof (cap_distance b G sp ready m before initial Layout Entry) as Space.
  assert (Distance : U (regs (machine s) RSP) - Z.of_nat (stackLow G) = 1073741752).
  { rewrite Stack. unfold callSP. rewrite (returned_stack _ _ _ Return), add_sub_restore,
      (cap_stack _ _ _ _ _ Cap). lia. }
  destruct (presize_locals_bounds G (machine s) (presize_bounds _ _ _ _ At)
    ltac:(lia)) as [Bounds Room].
  constructor.
  - exact At.
  - exact Distance.
  - intros q Outside.
    pose proof (proj2 (pin_return_frame b G sp ready m before initial start returned
      Layout Entry Cap Return)) as Frame.
    assert (Call : CallRoom G (machine returned)).
    { unfold CallRoom. rewrite (pin_caller_stack _ _ _ _ _ _ Cap Return).
      exact (proj2 (cap_locals_bounds G (machine initial) (address (stackLow G))
        (branch_bounds b G sp ready m before initial Entry) ltac:(lia))). }
    apply Keep; intro Hit; apply Outside.
    + exact (@call_region_stack G _ 7 (pin_bounds _ _ _ Frame) Call q Hit).
    + exact (pin_slot_region G m _ 16 Layout Frame ltac:(lia) q Hit).
    + exact (pin_slot_region G m _ 40 Layout Frame ltac:(lia) q Hit).
  - exact (presize_input_length G input pins (presizeReserved (machine s)) Table
      (presize_memory _ _ _ _ At) (presize_table _ _ _ _ At)).
  - exact Bounds.
  - exact Room.
Qed.

End X64PresizeFrame.
Print Assumptions X64PresizeFrame.presize_input_length.
Print Assumptions X64PresizeFrame.presize_pin_effects.
Print Assumptions X64PresizeFrame.presize_entry_frame.
