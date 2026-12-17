(** Advance the allocation cursor and prepare all three string arguments.
    Both the source heap and the current physical memory reflect the update. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64CheckAPinStart X64RomNamesHead X64RomNameBytes X64RomBlock X64RomParentSteps
  X64RomParentFrame X64RomArenaReads X64RomCopyPrepRun X64RomCopyRun
  X64RomCommitBytes X64RomCommitSource X64RomCommitSteps X64RomCommitFrame
  X64NanonResumeNumeric X64ExecutionBound X64NumericExecution
  AguaL AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaCheckerTable.
Import X64Words X64 X64Memory X64MemoryFrames
  X64CheckAPinStart X64RomNamesHead X64RomNameBytes X64RomBlock X64RomParentSteps
  X64RomParentFrame X64RomArenaReads X64RomCopyPrepRun X64RomCopyRun
  X64RomCommitBytes X64RomCommitSource X64RomCommitSteps X64RomCommitFrame
  X64NanonResumeNumeric X64ExecutionBound X64NumericExecution
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomCommitRun.
Local Lemma done (Q : state -> Prop) s : Q s -> resume 0 Q s.
Proof. exact (fun H => H). Qed.
Local Opaque resume load X64.store checkerTable.

Local Lemma args_slot d i value :
  NameSlot d i value -> NameSlot (argsReady d) i value.
Proof. exact (fun H => H). Qed.

Lemma kept_table d G : regs (afterSecond d G) R15 = regs d R15.
Proof. reflexivity. Qed.
Lemma kept_fuel d G : regs (afterSecond d G) R14 = regs d R14.
Proof. reflexivity. Qed.

Definition ProtectedCommit b G :=
  forall i, inside commitBlock i ->
    OffControl G (romNameOffset b i) /\ ~ InStack G (Z.to_nat (U (romNameOffset b i))).
Definition postCommit G d := argsReady (spilled G d).

Record CommitResult b G input pins origin v : Prop := {
  cm_pc : pc v = romNameOffset b 791;
  cm_prior : exists u, CopyResult b G input pins origin u /\
    machine v = postCommit G (machine u) /\
    (forall j value, (j <= 14)%nat -> j <> 5%nat ->
      NameSlot (machine u) j value -> NameSlot (machine v) j value);
  cm_mem : MemRel G (advancedHeap input pins) (dmem (machine v));
  cm_bounds : FrameBounds G (machine v) 14;
  cm_table : U (regs (machine v) R15) = Z.of_nat (tableAddress G);
  cm_fuel : U (regs (machine v) R14) = 4611686018427366516;
  cm_parent : regs (machine v) RDI = W 0;
  cm_pointer : regs (machine v) R8 = W 0;
  cm_size : regs (machine v) R9 = W 2;
  cm_slot : NameSlot (machine v) 5 (W 0);
  cm_source : CommitSource input pins
}.

Definition CommitKeep G d t := forall q,
  ~ InStack G (Z.to_nat (U q)) -> OffControl G q -> dmem t q = dmem d q.

Theorem read_commit b G input pins origin u :
  LayoutOk G -> layoutTable G = checkerTable -> ProtectedCommit b G ->
  CopyResult b G input pins origin u -> BlockImage commitBlock b (dmem (machine u)) ->
  forall bits, exists v rest, drive numericExecute 8 u bits = Some (v,rest) /\
    CommitResult b G input pins origin v /\ regs (machine v) RSP = regs (machine u) RSP /\
    CommitKeep G (machine u) (machine v).
Proof.
  intros Layout Table Off Prior Image bits.
  pose (d := machine u). pose (e := committed G d).
  pose (s := spilled G d). pose (out := State (postCommit G d) (romNameOffset b 791)).
  destruct (copy_prior _ _ _ _ _ _ Prior) as [p [Before [Eq Slots]]].
  pose proof (cp_frame _ _ _ _ _ _ Before) as Parent.
  assert (Base : U (regs d R15) = Z.of_nat (tableAddress G)).
  { unfold d. rewrite Eq, kept_table. exact (pf_table _ _ _ _ _ _ Parent). }
  assert (Fuel : U (regs d R14) = 4611686018427366516).
  { unfold d. rewrite Eq, kept_fuel. exact (pf_fuel _ _ _ _ _ _ Parent). }
  destruct (copy_final _ _ _ _ _ _ Prior) as [M _ Bounds _ _ _].
  pose proof (Slots 8%nat _ ltac:(lia) ltac:(lia) (cp_ptr _ _ _ _ _ _ Before)) as Cursor.
  pose proof (Slots 7%nat _ ltac:(lia) ltac:(lia) (cp_size _ _ _ _ _ _ Before)) as Size.
  pose proof (Slots 2%nat _ ltac:(lia) ltac:(lia) (cp_handle _ _ _ _ _ _ Before)) as Handle.
  pose proof (Slots 4%nat _ ltac:(lia) ltac:(lia) (cp_word _ _ _ _ _ _ Before)) as Word.
  pose proof (cursor_address G d Layout Table Base) as Address.
  destruct (commit_word G input pins d Layout Table Bounds M) as [Own [New [Keep Locals]]].
  assert (Code : BlockImage commitBlock b (dmem e)).
  { apply (block_frame Image). intros i H. exact (Keep _ (proj1 (Off i H))). }
  destruct (commit_local G (advancedHeap input pins) e Layout Bounds New)
    as [LocalOwn [After [Saved [Pointer Old]]]].
  assert (Ready : BlockImage commitBlock b (dmem s)).
  { apply (block_frame Code). intros i H. exact (Saved _ (proj2 (Off i H))). }
  assert (Preserve : forall j value, (j <= 14)%nat -> j <> 5%nat ->
      NameSlot d j value -> NameSlot s j value).
  { intros j value J Diff Read. exact (Old j value J Diff (Locals j value J Read)). }
  pose (Q := fun z => z = out).
  assert (Run : resume 8 Q u).
  { refine (resume_at_pc 8 Q u _ (copy_pc _ _ _ _ _ _ Prior) _).
    exact (write_and_spill b G d 3 Q Image Cursor Size Address Own Code
      (Locals 8%nat _ ltac:(lia) Cursor) LocalOwn
      (prepare_args b s 0 Q Ready
        (Preserve 2%nat _ ltac:(lia) ltac:(lia) Handle) Pointer
        (Preserve 4%nat _ ltac:(lia) ltac:(lia) Word) (done Q out eq_refl))). }
  destruct (runs _ _ _ Run bits) as [v [rest [Exec Final]]].
  change (v = out) in Final. subst v.
  exists out,rest. split; [exact Exec|]. split.
  - constructor.
    + reflexivity.
    + exists u. split; [exact Prior|]. split; [reflexivity|].
      intros j value J Diff Read. exact (args_slot s j value (Preserve j value J Diff Read)).
    + exact After.
    + exact Bounds.
    + exact Base.
    + exact Fuel.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + exact (args_slot s 5 (W 0) Pointer).
    + exact (generated_commit input pins).
  - split; [reflexivity|]. intros q Stack Away.
    exact (eq_trans (Saved q Stack) (Keep q Away)).
Qed.
End X64RomCommitRun.
