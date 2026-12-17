(** The final spill and 32-bit guard. This branch precedes the first
    reserved-vector write. The upper bound itself is rejected. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CheckAPinBytes
  X64CodeOverlay X64InternalImage X64AbiMemRelHidden X64ExecutionBound X64NumericExecution
  X64NanonResumeNumeric X64RomParentSteps X64RomNamesHead X64RomPairFrame X64RomSortBytes
  X64ReservedRows X64ReservedSlots X64ReservedSteps X64ReservedCall X64RomPublishBytes
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame.
Import X64Words X64 X64Memory X64CheckAPinBytes X64CodeOverlay X64InternalImage
  X64AbiMemRelHidden X64ExecutionBound X64NumericExecution X64NanonResumeNumeric
  X64RomParentSteps X64RomNamesHead X64RomPairFrame X64RomSortBytes
  X64ReservedRows X64ReservedSlots X64ReservedSteps X64ReservedCall X64RomPublishBytes
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomPublishGuard.
Local Lemma done (Q : state -> Prop) s : Q s -> resume 0 Q s.
Proof. exact (fun H => H). Qed.
Local Opaque load X64.store resume.

Definition atWrites b d := State (capChecked d 4) (publishPC b 26).
Record PublishReady b G h d s : Prop := {
  pr_state : s = atWrites b d;
  pr_pc : pc s = publishPC b 26;
  pr_memory : MemRel G h (dmem (machine s));
  pr_image : LoadedImage (checkerImage b) (dmem (machine s));
  pr_bounds : FrameBounds G (machine s) 5;
  pr_space : Distance G (machine s) = 1073741712;
  pr_table : U (regs (machine s) R15) = Z.of_nat (tableAddress G);
  pr_fuel : regs (machine s) R14 = regs d R14;
  pr_fits : U (regs d RAX) < 4294967296;
  pr_flags : status (machine s) = capFlags d;
  pr_allowed : test CBE (status (machine s)) = false;
  pr_handle : NameSlot (machine s) 4 (regs d RAX);
  pr_other : forall j w, (j <= 5)%nat -> j <> 4%nat -> NameSlot d j w -> NameSlot (machine s) j w;
  pr_post : SPost G 5 d (machine s)
}.

Lemma publish_ready b G h d :
  FrameBounds G d 5 -> Distance G d = 1073741712 ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> U (regs d RAX) < 4294967296 ->
  MemRel G h (dmem (slotSaved d 4)) ->
  LoadedImage (checkerImage b) (dmem (slotSaved d 4)) ->
  Pres G (frameTop d 5) (dmem d) (dmem (slotSaved d 4)) ->
  PublishReady b G h d (atWrites b d).
Proof.
  intros Bounds Space Table Fits M Image Keep.
  assert (Flag : test CBE (status (capChecked d 4)) = false).
  { rewrite guard_flag. apply Z.leb_gt. exact Fits. }
  constructor.
  - reflexivity.
  - reflexivity.
  - exact M.
  - exact Image.
  - exact Bounds.
  - exact Space.
  - exact Table.
  - reflexivity.
  - exact Fits.
  - reflexivity.
  - exact Flag.
  - exact (current_slot d 4).
  - intros j w J Diff Old.
    exact (saved_slot d 4 (capChecked d 4) j w eq_refl eq_refl
      (name_slot_other d 4 j (regs d RAX) w ltac:(lia) J ltac:(lia) Old)).
  - constructor; [reflexivity|reflexivity|reflexivity|apply Z.le_refl|exact Keep].
Qed.

Theorem publish_guard b G h u :
  LayoutOk G -> StackSize G -> LayoutApart (checkerImage b) G ->
  0 <= b -> 2633170 + b < wordModulus ->
  pc u = afterSort b -> MemRel G h (dmem (machine u)) ->
  LoadedImage (checkerImage b) (dmem (machine u)) ->
  Distance G (machine u) = 1073741712 ->
  U (regs (machine u) R15) = Z.of_nat (tableAddress G) ->
  forall bits, exists s rest,
    drive numericExecute 4 u bits = Some (s,rest) /\
    (GuardRejected b G h 4 (machine u) s \/ PublishReady b G h (machine u) s).
Proof.
  intros Layout Size Apart Low High PC Mem Loaded Space Table bits.
  pose (d := machine u).
  destruct (post_bounds G d Size Space) as [Bounds _].
  destruct (spill_result b G h d 4 ltac:(lia) Layout Bounds Mem Apart Loaded)
    as [Own [M [Code Keep]]].
  pose proof (publish_image b _ Low High Loaded) as Before.
  pose proof (publish_image b _ Low High Code) as Image.
  pose (Q := fun s => GuardRejected b G h 4 d s \/ PublishReady b G h d s).
  assert (Run : resume 4 Q u).
  { refine (resume_at_pc 4 Q u _ PC _).
    eapply (guard_steps b (afterSort b) publishOctets 4 d 0 Q
      (publish_rows b) Before Own Image).
    unfold guardNext. apply done.
    destruct (4294967296 <=? U (regs d RAX)) eqn:Wide.
    - left. exact (rejected b G h d 4 (proj1 (Z.leb_le _ _) Wide) M Code Keep).
    - right. exact (publish_ready b G h d Bounds Space Table
        (proj1 (Z.leb_gt _ _) Wide) M Code Keep). }
  exact (runs _ _ _ Run bits).
Qed.

End X64RomPublishGuard.
