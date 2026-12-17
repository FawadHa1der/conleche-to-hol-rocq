(** On the published branch of the three guarded sibling calls,
    expose both words from the check_a frame. Retain the very same
    error, exhaustion and guard rejection alternatives. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64CodeOverlay X64CheckerCallBytes X64DriverReservedCalls
  X64CheckAOuter X64CheckACalls X64ExecutionBound
  X64NumericExecution X64MainMoves X64AbiMemRelHidden X64InternalImage
  X64RomNamesHead X64RomPairFrame X64RomPairRun X64RomLsBytes X64RomLsRun X64RomLsRestore
  X64ReservedRows X64ReservedEntry X64ReservedCall X64ReservedRestore X64ReservedRun
  X64RomZeroBytes X64RomZeroRun X64RomSuccBytes X64RomSuccRun X64RomSortBytes X64RomSortRun
  X64RomPublishGuard X64RomPublishResult X64RomPublishReturn
  X64DriverRomLs X64ReservedTrace AguaL AguaLCompileContext AguaLFunctionAllocation
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost AguaLReservedTail
  AguaCheckerTable AguaCheckerInlinedProgram AguaCheckerInlinedPart025 AguaCheckerInlinedPart026.
Import ListNotations X64Words X64 X64CodeOverlay X64CheckerCallBytes X64DriverReservedCalls
  X64CheckAOuter X64CheckACalls X64ExecutionBound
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
Module X64CheckAReturned.
Local Opaque drive numericExecute checkerTable AguaCheckerInlinedProgram AguaL.run secondDepth.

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
        NameSlot (machine final) 7 (afterCall b) /\
        NameSlot (machine final) 0 (W 0) /\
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

Lemma carry_published ls zero n u rest m :
  Setup b G -> Slots b G (machine u) ->
  X64DriverReservedCalls.Returned b G input pins y bits ret ls zero n u rest m ->
  Returned ls zero n u rest m.
Proof.
  intros SetupOk Old (ticks & final & last & Trace0 & Whole & Cases).
  exists ticks,final,last. split; [exact Trace0|]. split; [exact Whole|].
  destruct Cases as [Rejected|[Ticks [Pub Rest]]].
  - left. exact Rejected.
  - right. split; [exact Ticks|]. split; [exact Pub|].
    destruct (X64CheckAOuter.returned _ _ _ _ _ _ _ _
      (su_layout _ _ SetupOk) (su_size _ _ SetupOk) Old Pub) as [PC Arg].
    exact (conj PC (conj Arg Rest)).
Qed.

Lemma carry_sort ls zero n u rest m :
  Setup b G -> Distance G (machine u) = 1073741712 -> Slots b G (machine u) ->
  X64DriverReservedCalls.ThroughSort b G input pins y bits ret ls zero n u rest m ->
  ThroughSort ls zero n u rest m.
Proof.
  intros SetupOk Space Old Run. unfold X64DriverReservedCalls.ThroughSort in Run. unfold ThroughSort.
  eapply carry_leg; [exact SetupOk|lia|exact Space|exact Old| |exact Run].
  intros count v last t _ Saved. exact (carry_published ls zero count v last t SetupOk Saved).
Qed.

Lemma carry_succ ls n u rest m :
  Setup b G -> Distance G (machine u) = 1073741712 -> Slots b G (machine u) ->
  X64DriverReservedCalls.ThroughSucc b G input pins y bits ret ls n u rest m ->
  ThroughSucc ls n u rest m.
Proof.
  intros SetupOk Space Old Run. unfold X64DriverReservedCalls.ThroughSucc in Run. unfold ThroughSucc.
  eapply carry_leg; [exact SetupOk|lia|exact Space|exact Old| |exact Run].
  intros count v last t Dist Saved.
  exact (carry_sort ls (regs (machine u) RAX) count v last t SetupOk Dist Saved).
Qed.

Lemma carry_zero n u rest m :
  Setup b G -> Distance G (machine u) = 1073741712 -> Slots b G (machine u) ->
  X64DriverReservedCalls.ThroughZero b G input pins y bits ret n u rest m ->
  ThroughZero n u rest m.
Proof.
  intros SetupOk Space Old Run. unfold X64DriverReservedCalls.ThroughZero in Run. unfold ThroughZero.
  eapply carry_leg; [exact SetupOk|lia|exact Space|exact Old| |exact Run].
  intros count v last t Dist Saved.
  exact (carry_succ (regs (machine u) RAX) count v last t SetupOk Dist Saved).
Qed.

Theorem resume_slots t d s n u rest :
  Setup b G -> drive numericExecute n y bits = Some (u,rest) ->
  room t -> fullCall input pins = tailRun secondDepth t ->
  U (regs d R14) <= 4611686018427366514 -> NameSlot d 5 ret ->
  Slots b G (machine s) -> LsExit b G t s u -> (TPost G 0 (machine s) (machine u) -> LsRestored G d (machine u)) ->
  Finished b G input pins s u \/
  exists vs m, lsInline t = AguaL.Ok (vs,m) /\ lsOriginal t = AguaL.Ok (vs,m) /\
    regs (machine u) RAX = hd (W 0) vs /\ ThroughZero n u rest m.
Proof.
  intros SetupOk Prior Room Call Fuel Slot Old Exit Restore.
  pose proof (ls_cases b G t s u Exit) as Cases.
  destruct (exit_branch b G input pins "intern_ls" lsArgs t s (afterLs b) u
      (afterList secondDepth) Room Call Cases)
    as [Stop|[PC [Post [vs [m [Value [Original [Mem [Rax [Cap Answer]]]]]]]]]].
  - left. exact Stop.
  - right. exists vs,m. split; [exact Value|]. split; [exact Original|]. split; [exact Rax|].
    pose proof (Restore Post) as Frame.
    pose proof (lr_space _ _ _ Frame) as Dist.
    pose proof (X64CheckACalls.after_return _ _ _ _ SetupOk Old Post Dist) as Saved.
    apply (carry_zero n u rest m SetupOk Dist Saved).
    apply X64DriverReservedCalls.after_list; [exact SetupOk|exact Prior| |exact (lr_above _ _ _ Frame 5%nat ret ltac:(lia) Slot)].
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
End X64CheckAReturned.
