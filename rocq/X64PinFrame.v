(** The seven check_a locals survive the cap_check call and return.
    Recover their frame from the actual saved CALL state and the RET
    stack equation. Any complete word in this frame is owned, and a
    store to that word preserves the full physical heap relation. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames
  X64MemoryOwnership X64CallHoare X64CheckModeEntry X64CheckACapBytes
  X64CheckACapRun X64CheckACapInput X64CapGroupRun X64CapEpilogue
  AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalSeparation
  AguaLPhysicalMemoryFrame AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame.
Import X64Words X64 X64Memory X64MemoryFrames X64Frames
  X64MemoryOwnership X64CallHoare X64CheckModeEntry X64CheckACapBytes
  X64CheckACapRun X64CheckACapInput X64CapGroupRun X64CapEpilogue
  AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalSeparation
  AguaLPhysicalMemoryFrame AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64PinFrame.
Local Opaque capLocals.

Record PinFrame G m d : Prop := {
  pin_bounds : FrameBounds G d 7;
  pin_memory : MemRel G m (dmem d);
  pin_table : U (regs d R15) = Z.of_nat (tableAddress G);
  pin_remaining : U (regs d R14) = 4611686018427387899
}.

Lemma restore_prepared_stack d start ret s :
  machine start = callState d ret ->
  CapReturned (machine start) ret s ->
  regs (machine s) RSP = regs d RSP.
Proof.
  intros Start Return. rewrite Start in Return.
  exact (returned_call_stack d ret s Return).
Qed.

Lemma prepared_stack d start ret s :
  machine start = callState (burned (capSpilled d)) ret ->
  CapReturned (machine start) ret s -> regs (machine s) RSP = regs d RSP.
Proof.
  intros Start Return.
  refine (eq_trans (restore_prepared_stack _ _ _ _ Start Return) _).
  exact (@burned_frame (capSpilled d) RSP ltac:(discriminate)).
Qed.

Lemma pin_caller_stack b G m origin start s :
  AtCapCheck b G m origin start ->
  CapReturned (machine start) (afterCapCall b) s ->
  regs (machine s) RSP = regs (capLocals origin (address (stackLow G))) RSP.
Proof.
  intros Cap Return.
  exact (prepared_stack (capLocals origin (address (stackLow G)))
    start (afterCapCall b) s (cap_exact _ _ _ _ _ Cap) Return).
Qed.

Theorem pin_return_frame b G sp ready m before initial start s :
  LayoutOk G -> AtCheckA b G sp ready m before initial ->
  AtCapCheck b G m (machine initial) start ->
  CapReturned (machine start) (afterCapCall b) s ->
  pc s = afterCapCall b /\ PinFrame G m (machine s).
Proof.
  intros Layout Entry Cap Return.
  pose proof (returned_frame _ _ _ Return) as Keep.
  split; [exact (returned_pc _ _ _ Return)|constructor].
  - pose proof (branch_bounds b G sp ready m before initial Entry) as Bounds.
    pose proof (cap_distance b G sp ready m before initial Layout Entry) as Space.
    pose proof (cap_locals_bounds G (machine initial) (address (stackLow G))
      Bounds ltac:(lia)) as [Locals _].
    unfold FrameBounds, frameTop. rewrite (pin_caller_stack _ _ _ _ _ _ Cap Return).
    exact Locals.
  - rewrite (same_memory _ _ Keep). exact (cap_memory _ _ _ _ _ Cap).
  - rewrite (same_registers _ _ Keep R15) by discriminate.
    exact (cap_table _ _ _ _ _ Cap).
  - rewrite (same_registers _ _ Keep R14) by discriminate.
    exact (cap_remaining _ _ _ _ _ Cap).
Qed.

Lemma pin_slot_region G m d i :
  LayoutOk G -> PinFrame G m d -> (i+8 <= 56)%nat ->
  StackAddresses G (region (offset (regs d RSP) i) 8).
Proof.
  intros Layout Frame Fit q [j [J Eq]]. subst q. rewrite offset_add.
  pose proof (pin_bounds G m d Frame) as Bounds.
  rewrite (@frame_offset_coordinate G d 7 (i+j) Layout Bounds ltac:(lia)).
  exact (@frame_byte_stack G d 7 (i+j) Bounds ltac:(lia)).
Qed.

Lemma pin_owned G m d i :
  LayoutOk G -> PinFrame G m d -> (i+8 <= 56)%nat ->
  exists old, load 8 (dmem d) (offset (regs d RSP) i) = Some old.
Proof.
  intros Layout Frame Fit. apply load_owned. intros j J.
  rewrite <- (address_coordinate (offset (offset (regs d RSP) i) j)).
  apply (mem_stack (pin_memory _ _ _ Frame)).
  apply (pin_slot_region G m d i Layout Frame Fit).
  exists j. split; [exact J|reflexivity].
Qed.

Lemma pin_store_frame G m d i v :
  LayoutOk G -> PinFrame G m d -> (i+8 <= 56)%nat ->
  PinFrame G m (setMem d (store 8 (dmem d) (offset (regs d RSP) i) v)).
Proof.
  intros Layout Frame Fit. constructor.
  - exact (pin_bounds _ _ _ Frame).
  - eapply physical_memory_frame with (d:=d) (A:=region (offset (regs d RSP) i) 8).
    + exact Layout.
    + exact (pin_memory _ _ _ Frame).
    + exact (pin_slot_region G m d i Layout Frame Fit).
    + apply frame_store.
    + apply store_ownership.
  - exact (pin_table _ _ _ Frame).
  - exact (pin_remaining _ _ _ Frame).
Qed.

End X64PinFrame.
Print Assumptions X64PinFrame.pin_return_frame.
Print Assumptions X64PinFrame.pin_slot_region.
Print Assumptions X64PinFrame.pin_owned.
Print Assumptions X64PinFrame.pin_store_frame.
