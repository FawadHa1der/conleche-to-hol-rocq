(** Bind the exact generated function, prove its three arguments
    from the executed moves, then use the loop-aware compiler theorem.
    One result in RAX represents the first returned source word. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CodeOverlay X64ExecutionBound
  X64NumericExecution X64InternalImage X64CheckerCallBytes X64RomNamesHead X64RomPairRun
  X64ReservedTrace X64FrontCallFrame X64FrontRun X64CheckASibling X64CheckASiblingRun
  X64InstallCountBytes X64InstallFoldBytes X64InstallFoldCall
  AguaL AguaLCompileContext AguaLFunctionAllocation AguaLWFCalleeEntry
  AguaLNoCallFunctionComplete AguaLStatementContract AguaCheckerInlinedPart025
  AguaCheckerInlinedProgram.
Import ListNotations X64Words X64 X64Memory X64CodeOverlay X64ExecutionBound
  X64NumericExecution X64InternalImage X64CheckerCallBytes X64RomNamesHead X64RomPairRun
  X64ReservedTrace X64FrontCallFrame X64FrontRun X64CheckASibling X64CheckASiblingRun
  X64InstallCountBytes X64InstallFoldBytes X64InstallFoldCall
  AguaLCompileContext AguaLFunctionAllocation AguaLWFCalleeEntry
  AguaLNoCallFunctionComplete AguaLStatementContract.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64InstallFoldRun.

Definition foldInputs d := [W 0; regs d RAX; W 0].

Lemma fold_binding b :
  SiblingBinding b "install_fold_go" AguaCheckerInlinedFn0800 (foldPC b) 3.
Proof.
  constructor.
  - reflexivity.
  - refine (indexed_pc "ca_f_install_fold_go" 612214 b _ _).
    + vm_compute. reflexivity.
    + intro Eq. apply (f_equal U) in Eq. rewrite !U_W in Eq. discriminate.
  - reflexivity.
  - change (3 <= 6)%nat. lia.
  - vm_compute. lia.
  - reflexivity.
Qed.

Lemma fold_incoming b G h d s :
  FoldEntry b G h d s ->
  IncomingABI AguaCheckerInlinedFn0800 (foldInputs d) (machine s).
Proof.
  intro Entry. pose proof (se_other _ _ _ _ _ _ _ Entry) as Args. constructor.
  - change (forall j r, nth_error [RDI;R8;R9] j = Some r ->
      regs (machine s) r = nth j (foldInputs d) (W 0)).
    intros [|[|[|[|j]]]] r Hit; cbn [nth_error] in Hit; try discriminate;
      injection Hit as Eq; subst r.
    + exact (Args RDI ltac:(discriminate) ltac:(discriminate)).
    + exact (Args R8 ltac:(discriminate) ltac:(discriminate)).
    + exact (Args R9 ltac:(discriminate) ltac:(discriminate)).
  - intro Longer. change (6 < 3)%nat in Longer. lia.
Qed.

Local Opaque AguaCheckerInlinedProgram secondDepth frontDepth drive numericExecute.
Definition FoldExit b G h u s final :=
  SiblingExit b G "install_fold_go" AguaCheckerInlinedFn0800 (foldInputs (machine u)) h s
    (afterFold b) final.
Definition FoldSuccess b G h u s final vs m :=
  SiblingSuccess b G "install_fold_go" (foldInputs (machine u)) h
    (primed b u) s (afterFold b) final vs m.
Definition FoldStopped b G h u s final :=
  SiblingStopped b G "install_fold_go" (foldInputs (machine u)) h s final.

Theorem run_fold b G h u s :
  Setup b G -> CallerAt b G (installArgsPC b) h u -> FoldEntry b G h (machine u) s ->
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\ drive numericExecute steps s bits = Some (final,rest) /\
    FoldExit b G h u s final.
Proof.
  intros SetupOk Before Entry.
  exact (run_sibling b G (offset (installArgsPC b) 19) "install_fold_go"
    AguaCheckerInlinedFn0800 (foldInputs (machine u)) h (foldPC b) (afterFold b)
    (primed b u) s SetupOk (fold_binding b) (before_burn _ _ _ _ Before) Entry
    (fold_incoming _ _ _ _ _ Entry)).
Qed.

Theorem fold_cases b G h u s final :
  Setup b G -> CallerAt b G (installArgsPC b) h u -> FoldEntry b G h (machine u) s ->
  FoldExit b G h u s final ->
  (exists vs m, FoldSuccess b G h u s final vs m) \/ FoldStopped b G h u s final.
Proof.
  intros SetupOk Before Entry Exit.
  exact (sibling_cases b G (offset (installArgsPC b) 19) "install_fold_go"
    AguaCheckerInlinedFn0800 (foldInputs (machine u)) h (foldPC b) (afterFold b)
    (primed b u) s final SetupOk (fold_binding b) (before_burn _ _ _ _ Before) Entry Exit).
Qed.
End X64InstallFoldRun.
