(** Protect the caller of main. The checker touches the ABI window up
    through sp+7. The six callee saves end at sp+383. The next word,
    already present when main takes the job-count branch, belongs to
    its caller. Keep that word across all three later stack writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64CodeOverlay X64AbiOverlay X64CallHoare X64SetupStoreBytes X64PrintGuard
  X64OutputSteps X64OutputBytes X64OutputFrame X64OutputBoundary X64OutputReturn
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLGenLea AguaLStackFrames.
Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64CodeOverlay X64AbiOverlay X64CallHoare X64SetupStoreBytes X64PrintGuard
  X64OutputSteps X64OutputBytes X64OutputFrame X64OutputBoundary X64OutputReturn
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLGenLea AguaLStackFrames.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainReturnFrame.

Definition higher sp (m : memory) q :=
  if Z.of_nat (sp + 384) <=? U q then m q else None.

Lemma higher_loaded sp m : LoadedImage (higher sp m) m.
Proof.
  intros q x. unfold higher. destruct (Z.of_nat (sp+384) <=? U q); [trivial|discriminate].
Qed.

Lemma higher_apart sp m base size ip ni pp np :
  (base+size <= sp)%nat -> (ip+ni <= sp)%nat -> (pp+np <= sp)%nat ->
  Z.of_nat (sp+8) < wordModulus ->
  AbiImageApart (higher sp m) base size ip ni pp np sp.
Proof.
  intros Region Input Pins Fit k Range. unfold AbiAddress in Range.
  unfold higher. rewrite address_value by lia.
  destruct (Z.of_nat (sp+384) <=? Z.of_nat k) eqn:High; [|reflexivity].
  apply Z.leb_le in High. lia.
Qed.

Definition Incoming sp m target := load 8 m (address (sp+384)) = Some (U target).

Lemma retained_return sp prior now target :
  Z.of_nat (sp+392) < wordModulus ->
  LoadedImage (higher sp prior) now ->
  Incoming sp prior target -> Incoming sp now target.
Proof.
  intros Top Kept Read. unfold Incoming in *.
  pose proof (proj1 (@load_owned 8 prior (address (sp+384)))
    (ex_intro _ (U target) Read)) as Bytes.
  rewrite <- Read. apply load_ext. intros i I.
  destruct (Bytes i I) as [x At]. rewrite At. apply Kept.
  unfold higher. rewrite address_offset, address_value by lia.
  rewrite (proj2 (Z.leb_le (Z.of_nat (sp+384)) (Z.of_nat (sp+384+i))) ltac:(lia)).
  now rewrite address_offset in At.
Qed.

Lemma store_below sp m pos v target :
  Z.of_nat (sp+392) < wordModulus -> (pos+8 <= sp+384)%nat ->
  Incoming sp m target -> Incoming sp (store 8 m (address pos) (U v)) target.
Proof.
  intros Top Low Read. unfold Incoming. rewrite store_preserves_disjoint_word; [exact Read|].
  intros i j I J Equal. rewrite !address_offset in Equal.
  apply (f_equal U) in Equal. rewrite !address_value in Equal by lia. lia.
Qed.

Definition BranchFrame sp prior branch :=
  (exists x, load 8 (dmem branch) (regs branch RSP) = Some x) /\
  (forall target, Incoming sp prior target -> StackWords branch target).

Lemma pushed_frame sp prior d branch :
  Z.of_nat (sp+392) < wordModulus ->
  regs d RSP = address (sp+384) ->
  LoadedImage (higher sp prior) (dmem d) ->
  dmem branch = dmem (saved d) -> regs branch RSP = address (sp+376) ->
  BranchFrame sp prior branch.
Proof.
  intros Top Stack Kept Push Rsp.
  assert (Readable : exists x, load 8 (dmem branch) (regs branch RSP) = Some x).
  { rewrite Push, Rsp. unfold saved. cbn [dmem setMem setReg].
    rewrite (saved_address sp d Stack). exists (U (regs d RAX)). apply load_store_word. }
  split; [exact Readable|]. intros target Original. split; [exact Readable|].
  rewrite Push, Rsp. unfold saved. cbn [dmem setMem setReg].
  rewrite (saved_address sp d Stack).
  replace (add (address (sp+376)) (W 8)) with (address (sp+384))
    by (unfold address; rewrite W_add_W; apply (f_equal W); lia).
  exact (store_below sp (dmem d) (sp+376)%nat (regs d RAX) target Top ltac:(lia)
    (retained_return sp _ _ target Top Kept Original)).
Qed.

(** The output CALL overwrites only its own eight bytes. *)
Definition CallFrame sp prior branch out :=
  forall target, Incoming sp prior target ->
    (exists x, load 8 (dmem (machine out)) (regs branch RSP) = Some x) /\
    load 8 (dmem (machine out)) (add (regs branch RSP) (W 8)) = Some (U target).

Lemma after_call b sp prior branch out :
  BranchFrame sp prior branch -> Output b branch out -> CallFrame sp prior branch out.
Proof.
  intros [_ Keep] Sent target Old.
  destruct (Keep _ Old) as [First Second].
  rewrite (output_frame _ _ _ Sent).
  set (q := callSP branch).
  assert (Low : DisjointWords q (regs branch RSP)).
  { assert (A : offset q 8 = regs branch RSP) by exact (call_return_stack branch).
    pose proof (@array_words_disjoint q 0 1 ltac:(unfold wordModulus; lia)
      ltac:(unfold wordModulus; lia) ltac:(lia)) as Apart.
    change (DisjointWords (offset q 0) (offset q 8)) in Apart.
    now rewrite offset_zero,A in Apart. }
  assert (High : DisjointWords q (add (regs branch RSP) (W 8))).
  { assert (A : offset q 8 = regs branch RSP) by exact (call_return_stack branch).
    pose proof (@array_words_disjoint q 0 2 ltac:(unfold wordModulus; lia)
      ltac:(unfold wordModulus; lia) ltac:(lia)) as Apart.
    change (DisjointWords (offset q 0) (offset q (8+8))) in Apart.
    rewrite offset_zero, <- offset_add, A in Apart. exact Apart. }
  split.
  - rewrite store_preserves_disjoint_word by exact Low. exact First.
  - rewrite store_preserves_disjoint_word by exact High. exact Second.
Qed.

(** Only the return PC, restored stack pointer, sixteen stack bytes
    and 207 instruction bytes constrain a foreign return. In particular
    no assumption here names the caller's target or the returned status. *)
Definition Restores b called resumed :=
  let old := machine called in let now := machine resumed in
  load 8 (dmem old) (regs old RSP) = Some (U (pc resumed)) /\
  regs now RSP = add (regs old RSP) (W 8) /\
  (forall i, (i < 16)%nat ->
    dmem now (offset (regs now RSP) i) = dmem old (offset (regs now RSP) i)) /\
  (forall i, (i < 207)%nat ->
    dmem now (offset (site b 1499827) i) = dmem old (offset (site b 1499827) i)).

Theorem restore_return b sp prior branch out called resumed target :
  CallFrame sp prior branch out -> Incoming sp prior target ->
  machine called = machine out -> regs (machine out) RSP = callSP branch ->
  Loaded (dmem (machine out)) b ->
  Restores b called resumed -> LibraryReturn b called resumed target.
Proof.
  intros Frame Old Same Stack Code [Ret [SP [Bytes Text]]].
  split; [exact Ret|]. split; [exact SP|].
  rewrite Same in Bytes, Text, SP. rewrite Stack, call_return_stack in SP.
  split.
  - intros i x Cell.
    assert (Bound : (i < List.length outputText)%nat).
    { apply nth_error_Some. rewrite Cell. discriminate. }
    rewrite (Text i ltac:(pose proof output_size; lia)). exact (Code i x Cell).
  - destruct (Frame target Old) as [[v Read] EndAt].
    unfold StackWords. rewrite SP in Bytes |- *. split.
    + exists v. rewrite <- Read. apply load_ext. intros i I. apply Bytes. lia.
    + rewrite <- EndAt. apply load_ext. intros i I.
      change (dmem (machine resumed) (offset (offset (regs branch RSP) 8) i) =
              dmem (machine out) (offset (offset (regs branch RSP) 8) i)).
      rewrite offset_add. apply Bytes. lia.
Qed.

End X64MainReturnFrame.
Print Assumptions X64MainReturnFrame.pushed_frame X64MainReturnFrame.after_call
  X64MainReturnFrame.restore_return.
