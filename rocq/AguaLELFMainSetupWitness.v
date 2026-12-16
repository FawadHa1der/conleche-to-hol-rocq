(** Consistency of the setup obligations. A prepared job-count state
    agreeing on the entire live stack interval exists for every
    successful prologue. This witness makes no reachability claim
    for the intervening setup, file I/O or foreign calls. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64ExecutionBound X64PLTExecution X64ELFMapping X64MainReturnFrame
  X64MainTail X64MainPrologue X64CallerExecution AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLELFChecker AguaLELFCallerStack AguaLELFCallerWord AguaLELFMainReturn
  AguaLELFTailABI AguaLELFMainPrologue AguaLELFMainSetup.
Import X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64ExecutionBound X64PLTExecution X64ELFMapping X64MainReturnFrame
  X64MainTail X64MainPrologue X64CallerExecution AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLELFChecker AguaLELFCallerStack AguaLELFCallerWord AguaLELFMainReturn
  AguaLELFTailABI AguaLELFMainPrologue AguaLELFMainSetup.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFMainSetupWitness.

Local Opaque U W add offset stackPointer pltExecute.

(** Successful equal little-endian loads have identical source bytes. *)
Lemma same_load n a b p v :
  load n a p = Some v -> load n b p = Some v ->
  forall i, (i < n)%nat -> a (offset p i) = b (offset p i).
Proof.
  revert p v. induction n as [|n IH]; intros p v First Second i I; [lia|].
  cbn [load] in First,Second.
  destruct (a p) as [x|] eqn:X; [|discriminate].
  destruct (load n a (add p (W 1))) as [u|] eqn:A; [|discriminate].
  destruct (b p) as [y|] eqn:Y; [|discriminate].
  destruct (load n b (add p (W 1))) as [w|] eqn:B; [|discriminate].
  injection First as Left. injection Second as Right.
  change (UB x + 256*u = v) in Left. change (UB y + 256*w = v) in Right.
  pose proof (UB_range x) as Xrange. pose proof (UB_range y) as Yrange.
  assert (Equal : u = w) by lia. subst w.
  destruct i as [|i].
  - rewrite offset_zero,X,Y. f_equal. apply (@unsigned_injective 8 x y).
    change (UB x = UB y). lia.
  - rewrite <- offset_next. exact (IH _ _ A B i ltac:(lia)).
Qed.

Lemma arrived_possible f value input mode d target after seed :
  Z.of_nat (List.length input) <= 64110976827376 ->
  AtSetup d target after ->
  Arrived f value input mode after (entry f value input mode (regs d) seed target).
Proof.
  intros Space (_ & _ & Saved & Word).
  split; [exists (regs d),seed,target; reflexivity|].
  set (job := startData f value input mode (regs d) seed target).
  pose proof (job_saves f value input mode (regs d) seed target Space) as Slots.
  pose proof (start_word f value input mode (regs d) seed target Space) as Read.
  fold job in Slots,Read.
  intros k Range. change (dmem job (address k) = dmem after (address k)).
  destruct (Nat.lt_ge_cases k (stackPointer+384)) as [Low|High].
  - set (i := (k-(stackPointer+336))%nat).
    assert (Pos : (stackPointer+336+i = k)%nat) by (unfold i; lia).
    destruct (nth_error (savedWords (regs d)) i) as [x|] eqn:At.
    + specialize (Slots _ _ At). specialize (Saved _ _ At).
      rewrite address_offset,Pos in Slots,Saved. now rewrite Slots,Saved.
    + apply nth_error_None in At. rewrite saved_size in At. unfold i in At. lia.
  - set (i := (k-(stackPointer+384))%nat).
    assert (Pos : (stackPointer+384+i = k)%nat) by (unfold i; lia).
    unfold Incoming in Read,Word.
    pose proof (same_load 8 (dmem job) (dmem after) (address (stackPointer+384))
      (U target) Read Word i ltac:(unfold i; lia)) as Same.
    now rewrite address_offset,Pos in Same.
Qed.

(** The state after the prologue itself may supply the background data
    to the preparation function. Its local registers need not have
    their eventual argument values yet. *)
Theorem compatible_runs f value input mode d target :
  FileAt f 1494160 prologue ->
  regs d RSP = address (stackPointer+384) ->
  Incoming stackPointer (dmem d) target -> Saves (dmem d) stackPointer ->
  Z.of_nat (List.length input) <= 64110976827376 -> jobs mode < 2 ->
  forall bits, exists after,
    drive pltExecute 7 (atMain f value d) bits = Some (State after (setupPC 4194304),bits) /\
    AtSetup d target after /\
    Arrived f value input mode after (entry f value input mode (regs d) after target) /\
    TailRun f value input mode (regs d) after target.
Proof.
  intros Slice Head Word Rooms Space Few bits.
  destruct (enter f value d target Slice Head Word Rooms bits) as (after & Steps & Facts).
  exists after. split; [exact Steps|]. split; [exact Facts|]. split.
  - exact (arrived_possible f value input mode d target after after Space Facts).
  - exact (sequential_tail f value input mode (regs d) after target Space Few).
Qed.

End AguaLELFMainSetupWitness.
Print Assumptions
  AguaLELFMainPrologue.enter
  AguaLELFMainSetup.main_cut
  AguaLELFMainSetupWitness.arrived_possible
  AguaLELFMainSetupWitness.compatible_runs.
