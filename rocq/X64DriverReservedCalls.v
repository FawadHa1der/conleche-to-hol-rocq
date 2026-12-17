(** The three siblings in source order, then four actual writes and RET.
    Keep the caller's return address across all three calls. Slots one
    and two carry the original list and zero handles across later calls. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64CodeOverlay X64ExecutionBound
  X64NumericExecution X64MainMoves X64AbiMemRelHidden X64InternalImage
  X64RomNamesHead X64RomPairFrame X64RomPairRun X64RomLsBytes X64RomLsRun X64RomLsRestore
  X64ReservedRows X64ReservedEntry X64ReservedCall X64ReservedRestore X64ReservedRun
  X64RomZeroBytes X64RomZeroRun X64RomSuccBytes X64RomSuccRun X64RomSortBytes X64RomSortRun
  X64RomPublishGuard X64RomPublishResult X64RomPublishReturn
  X64DriverRomLs X64ReservedTrace AguaL AguaLCompileContext AguaLFunctionAllocation
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost AguaLReservedTail
  AguaCheckerTable AguaCheckerInlinedProgram AguaCheckerInlinedPart025 AguaCheckerInlinedPart026.
Import ListNotations X64Words X64 X64CodeOverlay X64ExecutionBound
  X64NumericExecution X64MainMoves X64AbiMemRelHidden X64InternalImage
  X64RomNamesHead X64RomPairFrame X64RomPairRun X64RomLsBytes X64RomLsRun X64RomLsRestore
  X64ReservedRows X64ReservedEntry X64ReservedCall X64ReservedRestore X64ReservedRun
  X64RomZeroBytes X64RomZeroRun X64RomSuccBytes X64RomSuccRun X64RomSortBytes X64RomSortRun
  X64RomPublishGuard X64RomPublishResult X64RomPublishReturn
  X64DriverRomLs X64ReservedTrace AguaLCompileContext AguaLFunctionAllocation
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost AguaLReservedTail.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverReservedCalls.
Local Opaque drive numericExecute checkerTable AguaCheckerInlinedProgram AguaL.run secondDepth.

Definition finishSort ls zero (_ : word) : Branch := fun sort m => publish m ls zero sort.
Definition finishSucc ls zero := dispatch "intern_sort" true (finishSort ls zero).
Definition finishZero ls := dispatch "intern_succ" true (finishSucc ls).
Definition finishList := dispatch "intern_zero" false finishZero.

Section Caller.
Variable b : Z.
Variable G : physicalLayout.
Variables input pins : list byte.
Variable y : state.
Variable bits : Bits.
Variable ret : word.
Local Notation Trace := (Leg b G input pins y bits).
Local Notation Reached := (Ready b G input pins).

Definition Returned ls zero : ResumeAt :=
  fun n u rest m =>
  exists ticks final last,
    drive numericExecute ticks u rest = Some (final,last) /\
    drive numericExecute (n + ticks) y bits = Some (final,last) /\
    ((ticks = 4%nat /\ GuardRejected b G m 4 (machine u) final /\
        fullCall input pins = AguaL.Error (AguaL.Aborted (W 0))) \/
     (ticks = 19%nat /\ Published b G m (machine u) ls zero ret final /\
        U (regs (machine final) R14) <= 4611686018427366514 /\
        fullCall input pins = AguaL.Ok ([W 0], written m ls zero (regs (machine u) RAX)))).

Definition ThroughSort ls zero : ResumeAt :=
  Trace 3 true (internSortPC b) (afterSort b) "intern_sort" AguaCheckerInlinedFn0831
    (finishSort ls zero) (Returned ls zero).
Definition ThroughSucc ls : ResumeAt := fun n u rest m =>
  Trace 2 true (internSuccPC b) (afterSucc b) "intern_succ" AguaCheckerInlinedFn0832
    (finishSucc ls) (ThroughSort ls (regs (machine u) RAX)) n u rest m.
Definition ThroughZero : ResumeAt := fun n u rest m =>
  Trace 1 false (internZeroPC b) (afterZero b) "intern_zero" AguaCheckerInlinedFn0833
    finishZero (ThroughSucc (regs (machine u) RAX)) n u rest m.

Lemma after_sort ls zero succ n u rest m :
  Setup b G -> drive numericExecute n y bits = Some (u,rest) ->
  Reached (afterSort b) u m (finishSort ls zero succ) ->
  NameSlot (machine u) 1 ls -> NameSlot (machine u) 2 zero -> NameSlot (machine u) 5 ret ->
  Returned ls zero n u rest m.
Proof.
  intros [Layout Size Table Apart Low High] Before
    [PC Memory Loaded Space Base Fuel Room Call] L Z Ret.
  destruct (publish_guard b G m u Layout Size Apart Low High PC Memory Loaded Space Base rest)
    as [s [middle [Guard [Reject|Yes]]]].
  - exists 4%nat,s,middle. split; [exact Guard|]. split.
    + exact (drive_more numericExecute n 4 y bits u rest s middle Before Guard).
    + left. split; [reflexivity|]. split; [exact Reject|].
      rewrite Call. unfold guardValue. rewrite (wide _ (proj1 (proj2 Reject))). reflexivity.
  - destruct (publish_return b G m (machine u) s ls zero ret Layout Table Apart Low High
      Room Yes L Z Ret middle) as [final [last [Run PublishedRun]]].
    pose proof (drive_more numericExecute 4 15 u rest s middle final last Guard Run) as Suffix.
    exists 19%nat,final,last. split; [exact Suffix|]. split.
    + exact (drive_more numericExecute n 19 y bits u rest final last Before Suffix).
    + right. split; [reflexivity|]. split; [exact PublishedRun|].
      split; [rewrite (pub_fuel _ _ _ _ _ _ _ _ PublishedRun); exact Fuel|].
      rewrite Call. unfold guardValue. rewrite (narrow _ (pr_fits _ _ _ _ _ Yes)).
      exact (publish_ok _ _ _ _ Room).
Qed.

Lemma after_succ ls zero n u rest m :
  Setup b G -> drive numericExecute n y bits = Some (u,rest) ->
  Reached (afterSucc b) u m (finishSucc ls zero) ->
  NameSlot (machine u) 1 ls -> NameSlot (machine u) 2 zero -> NameSlot (machine u) 5 ret ->
  ThroughSort ls zero n u rest m.
Proof.
  intros SetupOk Before Good L Z Ret.
  refine (guarded_call b G input pins y bits (afterSucc b) sortOctets 3 true
    (internSortPC b) "intern_sort" AguaCheckerInlinedFn0831 (finishSort ls zero)
    (Returned ls zero) n u rest m ltac:(lia) (sort_slice b) (sort_rows b)
    sort_lookup (sort_label b) eq_refl ltac:(rewrite sort_frame; lia) sort_results
    SetupOk Before Good _).
  intros count s final last t Whole [At [_ Restored]].
  pose proof (rr_other _ _ _ _ Restored) as Keep.
  exact (after_sort ls zero (regs (machine u) RAX) count final last t SetupOk Whole At
    (Keep 1%nat ls ltac:(lia) ltac:(lia) L)
    (Keep 2%nat zero ltac:(lia) ltac:(lia) Z)
    (Keep 5%nat ret ltac:(lia) ltac:(lia) Ret)).
Qed.

Lemma after_zero ls n u rest m :
  Setup b G -> drive numericExecute n y bits = Some (u,rest) ->
  Reached (afterZero b) u m (finishZero ls) ->
  NameSlot (machine u) 1 ls -> NameSlot (machine u) 5 ret ->
  ThroughSucc ls n u rest m.
Proof.
  intros SetupOk Before Good L Ret.
  refine (guarded_call b G input pins y bits (afterZero b) succOctets 2 true
    (internSuccPC b) "intern_succ" AguaCheckerInlinedFn0832 (finishSucc ls)
    (ThroughSort ls (regs (machine u) RAX)) n u rest m ltac:(lia) (succ_slice b) (succ_rows b)
    succ_lookup (succ_label b) eq_refl ltac:(rewrite succ_frame; lia) succ_results
    SetupOk Before Good _).
  intros count s final last t Whole [At [_ Restored]].
  pose proof (rr_other _ _ _ _ Restored) as Keep.
  exact (after_succ ls (regs (machine u) RAX) count final last t SetupOk Whole At
    (Keep 1%nat ls ltac:(lia) ltac:(lia) L)
    (rr_local _ _ _ _ Restored)
    (Keep 5%nat ret ltac:(lia) ltac:(lia) Ret)).
Qed.

Theorem after_list n u rest m :
  Setup b G -> drive numericExecute n y bits = Some (u,rest) ->
  Reached (afterLs b) u m finishList -> NameSlot (machine u) 5 ret ->
  ThroughZero n u rest m.
Proof.
  intros SetupOk Before Good Ret.
  refine (guarded_call b G input pins y bits (afterLs b) zeroOctets 1 false
    (internZeroPC b) "intern_zero" AguaCheckerInlinedFn0833 finishZero
    (ThroughSucc (regs (machine u) RAX)) n u rest m ltac:(lia) (zero_slice b) (zero_rows b)
    zero_lookup (zero_label b) eq_refl ltac:(rewrite zero_frame; lia) zero_results
    SetupOk Before Good _).
  intros count s final last t Whole [At [_ Restored]].
  exact (after_zero (regs (machine u) RAX) count final last t SetupOk Whole At
    (rr_local _ _ _ _ Restored)
    (rr_other _ _ _ _ Restored 5%nat ret ltac:(lia) ltac:(lia) Ret)).
Qed.

Theorem resume_list t d s n u rest :
  Setup b G -> drive numericExecute n y bits = Some (u,rest) ->
  room t -> fullCall input pins = tailRun secondDepth t ->
  U (regs d R14) <= 4611686018427366514 -> NameSlot d 5 ret ->
  LsExit b G t s u -> (TPost G 0 (machine s) (machine u) -> LsRestored G d (machine u)) ->
  Finished b G input pins s u \/
  exists vs m, lsInline t = AguaL.Ok (vs,m) /\ lsOriginal t = AguaL.Ok (vs,m) /\
    regs (machine u) RAX = hd (W 0) vs /\ ThroughZero n u rest m.
Proof.
  intros SetupOk Prior Room Call Fuel Slot Exit Restore.
  pose proof (ls_cases b G t s u Exit) as Cases.
  destruct (exit_branch b G input pins "intern_ls" lsArgs t s (afterLs b) u
      (afterList secondDepth) Room Call Cases)
    as [Stop|[PC [Post [vs [m [Value [Original [Mem [Rax [Cap Answer]]]]]]]]]].
  - left. exact Stop.
  - right. exists vs,m. split; [exact Value|]. split; [exact Original|]. split; [exact Rax|].
    pose proof (Restore Post) as Frame.
    apply after_list; [exact SetupOk|exact Prior| |exact (lr_above _ _ _ Frame 5%nat ret ltac:(lia) Slot)].
    constructor.
    + exact PC.
    + exact Mem.
    + exact (proj1 (proj2 Exit)).
    + exact (lr_space _ _ _ Frame).
    + exact (lr_table _ _ _ Frame).
    + pose proof (lr_fuel _ _ _ Frame). lia.
    + exact Cap.
    + exact Answer.
Qed.
End Caller.
End X64DriverReservedCalls.
