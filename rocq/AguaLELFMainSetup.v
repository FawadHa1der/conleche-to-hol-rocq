(** A cut at the unfinished setup in main. Successful execution up to
    the SUB is proved from main's mapped entry. The job-count state may
    initially name ANY saved register vector and ANY incoming PC. If
    setup preserves just the 56 stack bytes, those parameters can be
    replaced by the actual values at main's entry. No execution from
    setupPC to the job-count load is asserted by this module. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64ExecutionBound X64CallerExecution X64PLTExecution X64ELFMapping
  X64MainTail X64MainReturnFrame X64MainPrologue
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLBufferCall AguaLCheckerImage
  AguaLELFChecker AguaLELFMainCall AguaLELFTailImage AguaLELFWholeImage
  AguaLELFCallerStack AguaLELFRequestImage AguaLELFCallerWord AguaLELFMainReturn
  AguaLELFTailABI AguaLELFMainPrologue.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64ExecutionBound X64CallerExecution X64PLTExecution X64ELFMapping
  X64MainTail X64MainReturnFrame X64MainPrologue
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLBufferCall AguaLCheckerImage
  AguaLELFChecker AguaLELFMainCall AguaLELFTailImage AguaLELFWholeImage
  AguaLELFCallerStack AguaLELFRequestImage AguaLELFCallerWord AguaLELFMainReturn
  AguaLELFTailABI AguaLELFMainPrologue.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFMainSetup.

Local Opaque heapBase heapSize stackPointer linked checkerText U W pltExecute.

Lemma same_bytes m p xs ys :
  BytesAt m p xs -> BytesAt m p ys -> List.length xs = List.length ys ->
  xs = ys.
Proof.
  revert p ys. induction xs as [|x xs IH]; intros p [|y ys] First Second Size;
    cbn [List.length] in Size; try discriminate; [reflexivity|].
  assert (Head : x = y).
  { pose proof (First 0%nat x eq_refl) as A.
    pose proof (Second 0%nat y eq_refl) as B. rewrite A in B. now injection B. }
  subst y. f_equal. apply (IH (offset p 1) ys); [| |lia].
  - intros i b At. rewrite offset_add. exact (First (Datatypes.S i) b At).
  - intros i b At. rewrite offset_add. exact (Second (Datatypes.S i) b At).
Qed.

(** Keep the memory conversion abstract over the image and addresses.
    Unfolding the concrete linked file here evaluates the whole image. *)
Lemma job_frame f text bias value base size ip sp input mode rs old :
  CheckerFile f text ->
  2642696 + bias <= Z.of_nat base -> (base + size <= ip)%nat ->
  (ip + List.length input + 24 <= sp)%nat ->
  Z.of_nat (sp+392) < wordModulus ->
  BytesAt (dmem (caller f bias value base size ip sp input mode rs old))
    (address (sp+336)) (savedWords rs).
Proof.
  intros FileOK Above Region Room Top i b At.
  assert (Bound : (i < List.length (savedWords rs))%nat).
  { apply nth_error_Some. rewrite At. discriminate. }
  rewrite saved_size in Bound. rewrite address_offset.
  change (dmem (prior f bias value base size ip sp input
    (withFrame base size sp mode rs old)) (address (sp+336+i)) = Some b).
  rewrite (external_byte f text bias value base size ip sp
    input (withFrame base size sp mode rs old) _ FileOK) by lia.
  rewrite buffer_outside by lia. unfold blank. rewrite address_value by lia.
  rewrite Nat2Z.id. cbv zeta.
  rewrite (proj2 (Nat.ltb_ge (sp+336+i) (base+size)) ltac:(lia)),
    (proj2 (Nat.ltb_ge (sp+336+i) (sp+8)) ltac:(lia)).
  rewrite !Bool.andb_false_r. cbn [orb dmem withFrame framed setMem].
  apply buffer_byte; [lia|exact At].
Qed.

(** Expose the saved byte image at the first job-count instruction.
    This is before the CALL that stores the checker's own return PC. *)
Lemma job_saves f value input mode rs d target :
  Z.of_nat (List.length input) <= 64110976827376 ->
  BytesAt (dmem (startData f value input mode rs d target))
    (address (stackPointer+336)) (savedWords rs).
Proof.
  intro Space. destruct (linked_image (octet f)) as [[Guard _] _].
  pose proof (checker_slices_at _ _ Guard) as FileOK.
  assert (Above : 2642696 + 4194304 <= Z.of_nat heapBase) by (rewrite heap_address; lia).
  assert (Top : Z.of_nat (stackPointer+392) < wordModulus).
  { rewrite Nat2Z.inj_add,stack_address. unfold wordModulus. lia. }
  assert (Room : (inputBase + List.length input + 24 <= stackPointer)%nat).
  { apply Nat2Z.inj_le. unfold inputBase.
    rewrite !Nat2Z.inj_add,heap_address,allocation_size,stack_address. lia. }
  assert (Region : (heapBase + heapSize <= inputBase)%nat) by exact (Nat.le_refl _).
  unfold startData.
  exact (job_frame _ checkerText _ _ _ _ _ _ _ _ _ _ FileOK Above Region Room Top).
Qed.

Lemma replace_vector f value input mode rs rs' seed target :
  savedWords rs' = savedWords rs ->
  entry f value input mode rs' seed target = entry f value input mode rs seed target.
Proof.
  intro Same. unfold entry,startData,caller,withFrame. now rewrite Same.
Qed.

(** The first clause is a shape obligation on the future job-count
    state. The second is a frame obligation on the intervening setup. *)
Definition Arrived f value input mode after jobsState :=
  (exists rs' seed target', jobsState = entry f value input mode rs' seed target') /\
  forall k, (stackPointer+336 <= k < stackPointer+392)%nat ->
    dmem (machine jobsState) (address k) = dmem after (address k).

Lemma resume f value input mode d target after jobsState :
  Z.of_nat (List.length input) <= 64110976827376 -> jobs mode < 2 ->
  AtSetup d target after ->
  Arrived f value input mode after jobsState ->
  exists seed, jobsState = entry f value input mode (regs d) seed target /\
    TailRun f value input mode (regs d) seed target.
Proof.
  intros Space Few (_ & _ & Saved & Word) [(rs' & seed & target' & Start) Kept].
  subst jobsState.
  change (forall k, (stackPointer+336 <= k < stackPointer+392)%nat ->
    dmem (startData f value input mode rs' seed target') (address k) =
    dmem after (address k)) in Kept.
  assert (Original : BytesAt (dmem (startData f value input mode rs' seed target'))
      (address (stackPointer+336)) (savedWords (regs d))).
  { intros i b At. assert (Bound : (i < List.length (savedWords (regs d)))%nat).
    { apply nth_error_Some. rewrite At. discriminate. }
    rewrite saved_size in Bound. rewrite address_offset,Kept by lia.
    specialize (Saved i b At). now rewrite address_offset in Saved. }
  assert (Same : savedWords rs' = savedWords (regs d)).
  { exact (same_bytes _ _ _ _ (job_saves f value input mode rs' seed target' Space)
      Original (eq_trans (saved_size rs') (eq_sym (saved_size (regs d))))). }
  assert (Return : target' = target).
  { pose proof (start_word f value input mode rs' seed target' Space) as Read.
    unfold Incoming in Read,Word.
    assert (SameWord : load 8 (dmem (startData f value input mode rs' seed target'))
        (address (stackPointer+384)) = load 8 (dmem after) (address (stackPointer+384))).
    { apply load_ext. intros i I. rewrite address_offset. apply Kept. lia. }
    rewrite SameWord,Word in Read. apply U_injective. congruence. }
  subst target'. exists seed. split.
  - exact (replace_vector f value input mode (regs d) rs' seed target Same).
  - exact (sequential_tail f value input mode (regs d) seed target Space Few).
Qed.

Theorem main_cut f value input mode d target :
  FileAt f 1494160 prologue ->
  regs d RSP = address (stackPointer+384) ->
  Incoming stackPointer (dmem d) target -> Saves (dmem d) stackPointer ->
  Z.of_nat (List.length input) <= 64110976827376 -> jobs mode < 2 ->
  forall bits, exists after,
    drive pltExecute 7 (atMain f value d) bits = Some (State after (setupPC 4194304),bits) /\
    AtSetup d target after /\
    forall jobsState, Arrived f value input mode after jobsState ->
      exists seed, jobsState = entry f value input mode (regs d) seed target /\
        TailRun f value input mode (regs d) seed target.
Proof.
  intros Slice Head Word Rooms Space Few bits.
  destruct (enter f value d target Slice Head Word Rooms bits) as (after & Steps & Facts).
  exists after. split; [exact Steps|]. split; [exact Facts|].
  intros jobsState Gap. exact (resume _ _ _ _ _ _ _ _ Space Few Facts Gap).
Qed.

End AguaLELFMainSetup.
