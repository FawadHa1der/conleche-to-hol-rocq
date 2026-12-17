(** Recover check_a slot 7 from the actual call and slot 0 from the
    cap_check argument spill. The pin loop writes different locals. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames
  X64CheckerCallBytes X64CheckACapRun X64CapGroupRun X64PresizeFrame X64RomPairFrame X64CheckAOuter
  X64FullFrame X64CallHoare X64CheckModeEntry X64CheckACapBytes X64CheckACapInput
  X64CapEpilogue X64PinFrame X64CheckAPinStart X64PinLoopFrame X64PinLoopExit
  X64DriverPinStart AguaL AguaLTable AguaLTableFacts AguaLCompilerLeaf AguaLCompilerFuel
  AguaLHeapView AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames
  AguaLStackOwnership AguaLPhysicalCallPush AguaLAbiInitialHeap AguaLCheckLoadedCapacity
  AguaCheckerTable.
Import X64Words X64 X64Memory X64MemoryFrames X64Frames
  X64CheckerCallBytes X64CheckACapRun X64CapGroupRun X64PresizeFrame X64RomPairFrame X64CheckAOuter X64FullFrame X64CallHoare
  X64CheckModeEntry X64CheckACapBytes X64CheckACapInput X64CapEpilogue X64PinFrame
  X64CheckAPinStart X64PinLoopFrame X64PinLoopExit X64DriverPinStart AguaLTable
  AguaLTableFacts AguaLCompilerLeaf AguaLCompilerFuel AguaLHeapView AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLPhysicalTableState AguaLProtectedMemory AguaLStatementPost
  AguaLPhysicalFrame AguaLStackFrames AguaLStackOwnership AguaLPhysicalCallPush
  AguaLAbiInitialHeap AguaLCheckLoadedCapacity.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64CheckASaved.
Local Opaque load X64.store loaded.

Lemma cap_saved b G sp ready m before initial start :
  LayoutOk G -> StackSize G -> AtCheckA b G sp ready m before initial ->
  AtCapCheck b G m (machine initial) start -> Slots b G (machine start).
Proof.
  intros Layout Size Entry Cap.
  pose proof (cap_distance b G sp ready m before initial Layout Entry) as Space.
  pose proof (cap_stack _ _ _ _ _ Cap) as Stack.
  intros i v [[-> ->]|[-> ->]].
  - assert (Address : addressAt G 7 = regs (machine initial) RSP).
    { unfold addressAt. rewrite <- (W_U (regs (machine initial) RSP)). f_equal. lia. }
    rewrite Address, <- (branch_return _ _ _ _ _ _ _ Entry). apply load_ext.
    intros j J. pose (q := offset (regs (machine initial) RSP) j).
    assert (Above : U (regs (machine initial) RSP) <= U q).
    { unfold q,offset. pose proof (layout_stack_end Layout).
      unfold StackSize in Size. rewrite U_W,Z.mod_small by lia. lia. }
    pose (l := capLocals (machine initial) (address (stackLow G))).
    rewrite (cap_exact _ _ _ _ _ Cap) in Stack |- *.
    change (U (callSP (burned (capSpilled l))) = U (regs (machine initial) RSP) - 64) in Stack.
    change (dmem (callState (burned (capSpilled l)) (afterCapCall b)) q = dmem l q).
    rewrite (full_memory (call_effects (burned (capSpilled l)) (afterCapCall b))).
    + change (dmem (capSpilled l) q = dmem l q).
      apply (frame_memory (frame_store 8 l (regs l RSP) (U (regs l RDI)))).
      apply below_word. change (U (sub (regs (machine initial) RSP) (W 56)) + 8 <= U q).
      rewrite subtract_small by lia. lia.
    + apply below_word. lia.
  - assert (Address : addressAt G 0 = offset (regs (machine start) RSP) 8).
    { unfold addressAt,offset. f_equal. lia. }
    rewrite Address, (cap_argument _ _ _ _ _ Cap), (cap_zero _ _ _ _ _ Cap).
    reflexivity.
Qed.

Theorem presize_slots b G sp ready input pins before initial start returned out s :
  let m := loaded input pins in
  LayoutOk G -> StackSize G ->
  AtCheckA b G sp ready m before initial ->
  AtCapCheck b G m (machine initial) start ->
  CapReturned (machine start) (afterCapCall b) returned ->
  PinOutcome b G input pins initial returned out ->
  ReachedPresize b G m (machine out) s ->
  Slots b G (machine s).
Proof.
  intros m Layout Size Entry Cap Return [_ [Init _]] Reached.
  destruct (presize_pin_effects b G m (machine returned) (machine out) s
    (List.length pins) Init Reached) as [_ Keep].
  pose proof (cap_distance b G sp ready m before initial Layout Entry) as Space.
  assert (SP : U (regs (machine returned) RSP) = Z.of_nat (stackLow G) + 1073741760).
  { rewrite (pin_caller_stack _ _ _ _ _ _ Cap Return).
    change (U (sub (regs (machine initial) RSP) (W 56)) = Z.of_nat (stackLow G) + 1073741760).
    rewrite subtract_small by lia. lia. }
  refine (cells b G (machine start) (machine s) Layout Size
    (cap_saved _ _ _ _ _ _ _ _ Layout Size Entry Cap) _).
  intros q _ Wd. transitivity (dmem (machine returned) q).
  - apply Keep.
    + apply below_word. unfold callSP. rewrite subtract_small by lia. unfold Watched in Wd. lia.
    + exact (between G _ 16 q SP ltac:(lia) Layout Size Wd).
    + exact (between G _ 40 q SP ltac:(lia) Layout Size Wd).
  - rewrite (same_memory _ _ (returned_frame _ _ _ Return)). reflexivity.
Qed.

End X64CheckASaved.
