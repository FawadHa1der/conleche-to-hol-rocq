(** The post-guard suffix is three triples of instructions for the
    handles, two for the count, and four through the actual RET.
    Every descriptor read and every instruction fetch uses the memory
    produced by the preceding writes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64CodeOverlay X64InternalImage X64AbiMemRelHidden
  X64ExecutionBound X64NumericExecution X64NanonResumeNumeric X64MainMoves X64RomParentSteps
  X64RomNamesHead X64RomPairFrame X64RomSortBytes X64ReservedCall X64RomPublishBytes
  X64RomPublishGuard X64RomPublishSteps X64RomPublishCell X64RomPublishFrame X64RomPublishResult
  AguaLReservedTail AguaLPhysicalLayout AguaLPhysicalMemory AguaCheckerTable.
Import X64Words X64 X64CodeOverlay X64InternalImage X64AbiMemRelHidden
  X64ExecutionBound X64NumericExecution X64NanonResumeNumeric X64MainMoves X64RomParentSteps
  X64RomNamesHead X64RomPairFrame X64RomSortBytes X64ReservedCall X64RomPublishBytes
  X64RomPublishGuard X64RomPublishSteps X64RomPublishCell X64RomPublishFrame X64RomPublishResult
  AguaLReservedTail AguaLPhysicalLayout AguaLPhysicalMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomPublishReturn.
Local Lemma done (Q : state -> Prop) s : Q s -> resume 0 Q s.
Proof. exact (fun H => H). Qed.
Local Opaque load X64.store resume checkerTable handleWrite countWrite returned update written.

Lemma frame_code b G m d ls zero ret t :
  0 <= b -> 2633170 + b < wordModulus ->
  WriteFrame b G m d ls zero ret t -> PublishImage b (dmem t).
Proof.
  intros Low High Frame.
  exact (publish_image b _ Low High (wf_image _ _ _ _ _ _ _ _ Frame)).
Qed.

Lemma publish_steps b G m d s ls zero ret :
  LayoutOk G -> layoutTable G = checkerTable -> LayoutApart (checkerImage b) G ->
  0 <= b -> 2633170 + b < wordModulus ->
  room m -> PublishReady b G m d s ->
  NameSlot d 1 ls -> NameSlot d 2 zero -> NameSlot d 5 ret ->
  resume 15 (Published b G m d ls zero ret) s.
Proof.
  intros Layout Table Apart Low High Room Ready ListSlot ZeroSlot Return.
  pose proof (write_start b G m d s ls zero ret Room Ready ListSlot ZeroSlot Return) as F0.
  pose (x := machine s).
  destruct (write_handle b G m d ls zero ret x 52 ls Layout Table Apart F0 ltac:(lia))
    as [Base1 Own1 Read1 F1].
  pose (a := handleWrite G x 52 ls).
  destruct (write_handle b G _ d ls zero ret a 53 zero Layout Table Apart F1 ltac:(lia))
    as [Base2 Own2 Read2 F2].
  pose (c := handleWrite G a 53 zero).
  destruct (write_handle b G _ d ls zero ret c 54 (regs d RAX) Layout Table Apart F2 ltac:(lia))
    as [Base3 Own3 Read3 F3].
  pose (e := handleWrite G c 54 (regs d RAX)).
  destruct (write_count b G _ d ls zero ret e Layout Table Apart F3)
    as [Base4 Own4 Read4 F4].
  pose (t := countWrite G e).
  pose proof (four_cells G x a c e t ls zero (regs d RAX) Read1 Read2 Read3 Read4) as Cells.
  rewrite update_written in F4.
  pose proof (release_result b G m d ls zero ret t Layout Room F4 Cells) as Result.
  pose (Q := Published b G m d ls zero ret).
  refine (resume_at_pc 15 Q s _ (pr_pc _ _ _ _ _ Ready) _).
  eapply (ls_steps b G x ls 12 Q (frame_code _ _ _ _ _ _ _ _ Low High F0)
    (wf_list _ _ _ _ _ _ _ _ F0) Base1 Own1).
  eapply (zero_steps b G a zero 9 Q (frame_code _ _ _ _ _ _ _ _ Low High F1)
    (wf_zero _ _ _ _ _ _ _ _ F1) Base2 Own2).
  eapply (sort_steps b G c (regs d RAX) 6 Q (frame_code _ _ _ _ _ _ _ _ Low High F2)
    (wf_sort _ _ _ _ _ _ _ _ F2) Base3 Own3).
  eapply (count_steps b G e 4 Q (frame_code _ _ _ _ _ _ _ _ Low High F3) Base4 Own4).
  exact (return_steps b t ret 0 Q (frame_code _ _ _ _ _ _ _ _ Low High F4)
    (wf_ret _ _ _ _ _ _ _ _ F4) (done Q _ Result)).
Qed.

Theorem publish_return b G m d s ls zero ret :
  LayoutOk G -> layoutTable G = checkerTable -> LayoutApart (checkerImage b) G ->
  0 <= b -> 2633170 + b < wordModulus ->
  room m -> PublishReady b G m d s ->
  NameSlot d 1 ls -> NameSlot d 2 zero -> NameSlot d 5 ret ->
  forall bits, exists final rest,
    drive numericExecute 15 s bits = Some (final,rest) /\
    Published b G m d ls zero ret final.
Proof.
  intros Layout Table Apart Low High Room Ready L Z Ret.
  exact (runs _ _ _ (publish_steps b G m d s ls zero ret Layout Table Apart
    Low High Room Ready L Z Ret)).
Qed.

Theorem publish_complete b G m u ls zero ret :
  LayoutOk G -> StackSize G -> layoutTable G = checkerTable -> LayoutApart (checkerImage b) G ->
  0 <= b -> 2633170 + b < wordModulus ->
  pc u = afterSort b -> MemRel G m (dmem (machine u)) ->
  LoadedImage (checkerImage b) (dmem (machine u)) ->
  Distance G (machine u) = 1073741712 ->
  U (regs (machine u) R15) = Z.of_nat (tableAddress G) ->
  room m -> NameSlot (machine u) 1 ls -> NameSlot (machine u) 2 zero -> NameSlot (machine u) 5 ret ->
  forall bits, exists ticks final rest,
    drive numericExecute ticks u bits = Some (final,rest) /\
    ((ticks = 4%nat /\ GuardRejected b G m 4 (machine u) final) \/
     (ticks = 19%nat /\ Published b G m (machine u) ls zero ret final)).
Proof.
  intros Layout Size Table Apart Low High PC M Image Space Base Room L Z Ret bits.
  destruct (publish_guard b G m u Layout Size Apart Low High PC M Image Space Base bits)
    as [s [middle [Guard [Error|Ready]]]].
  - exists 4%nat,s,middle. split; [exact Guard|]. left. exact (conj eq_refl Error).
  - destruct (publish_return b G m (machine u) s ls zero ret Layout Table Apart Low High
      Room Ready L Z Ret middle) as [final [rest [Trace Result]]].
    exists 19%nat,final,rest. split.
    + exact (drive_more numericExecute 4 15 u bits s middle final rest Guard Trace).
    + right. exact (conj eq_refl Result).
Qed.

End X64RomPublishReturn.
