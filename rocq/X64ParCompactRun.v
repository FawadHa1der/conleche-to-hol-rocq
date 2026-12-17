(** Bind par_compact to its checked label and generated declaration.
    Both physical arguments are established by the live caller frame.
    The same bounded execution supplies inlined and source results. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CodeOverlay X64ExecutionBound
  X64NumericExecution X64InternalImage X64CheckerCallBytes X64RomNamesHead X64RomPairRun
  X64ReservedTrace X64FrontCallFrame X64FrontRun X64CheckASibling X64CheckASiblingRun
  X64InstallFoldBytes X64ParCompactBytes X64ParCompactCall
  AguaL AguaLCompileContext AguaLFunctionAllocation AguaLWFCalleeEntry
  AguaLNoCallFunctionComplete AguaLStatementContract AguaCheckerInlinedPart038
  AguaCheckerInlinedProgram.
Import ListNotations X64Words X64 X64Memory X64CodeOverlay X64ExecutionBound
  X64NumericExecution X64InternalImage X64CheckerCallBytes X64RomNamesHead X64RomPairRun
  X64ReservedTrace X64FrontCallFrame X64FrontRun X64CheckASibling X64CheckASiblingRun
  X64InstallFoldBytes X64ParCompactBytes X64ParCompactCall
  AguaLCompileContext AguaLFunctionAllocation AguaLWFCalleeEntry
  AguaLNoCallFunctionComplete AguaLStatementContract.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64ParCompactRun.

Definition compactInputs d := [regs d RAX; W 0].

Lemma compact_binding b :
  SiblingBinding b "par_compact" AguaCheckerInlinedFn1231 (compactPC b) 2.
Proof.
  constructor.
  - reflexivity.
  - refine (indexed_pc "ca_f_par_compact" 837811 b _ _).
    + vm_compute. reflexivity.
    + intro Eq. apply (f_equal U) in Eq. rewrite !U_W in Eq. discriminate.
  - reflexivity.
  - change (2 <= 6)%nat. lia.
  - vm_compute. lia.
  - reflexivity.
Qed.

Lemma compact_incoming b G h u s :
  CompactEntry b G h u s ->
  IncomingABI AguaCheckerInlinedFn1231 (compactInputs (machine u)) (machine s).
Proof.
  intros [_ Entry]. pose proof (se_other _ _ _ _ _ _ _ Entry) as Args. constructor.
  - change (forall j r, nth_error [RDI;R8] j = Some r ->
      regs (machine s) r = nth j (compactInputs (machine u)) (W 0)).
    intros [|[|[|j]]] r Hit; cbn [nth_error] in Hit; try discriminate;
      injection Hit as Eq; subst r.
    + exact (Args RDI ltac:(discriminate) ltac:(discriminate)).
    + exact (Args R8 ltac:(discriminate) ltac:(discriminate)).
  - intro Longer. change (6 < 2)%nat in Longer. lia.
Qed.

Local Opaque AguaCheckerInlinedProgram secondDepth frontDepth drive numericExecute.
Definition CompactExit b G h u s final :=
  SiblingExit b G "par_compact" AguaCheckerInlinedFn1231 (compactInputs (machine u)) h s
    (afterCompact b) final.
Definition CompactSuccess b G h u s final vs m :=
  SiblingSuccess b G "par_compact" (compactInputs (machine u)) h
    (staged b u) s (afterCompact b) final vs m.
Definition CompactStopped b G h u s final :=
  SiblingStopped b G "par_compact" (compactInputs (machine u)) h s final.

Theorem run_compact b G h u s :
  Setup b G -> CompactEntry b G h u s ->
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\ drive numericExecute steps s bits = Some (final,rest) /\
    CompactExit b G h u s final.
Proof.
  intros SetupOk Entry.
  exact (run_sibling b G (offset (afterFold b) 14) "par_compact"
    AguaCheckerInlinedFn1231 (compactInputs (machine u)) h (compactPC b) (afterCompact b)
    (staged b u) s SetupOk (compact_binding b) (proj1 Entry) (proj2 Entry)
    (compact_incoming _ _ _ _ _ Entry)).
Qed.

Theorem compact_cases b G h u s final :
  Setup b G -> CompactEntry b G h u s ->
  CompactExit b G h u s final ->
  (exists vs m, CompactSuccess b G h u s final vs m) \/ CompactStopped b G h u s final.
Proof.
  intros SetupOk Entry Exit.
  exact (sibling_cases b G (offset (afterFold b) 14) "par_compact"
    AguaCheckerInlinedFn1231 (compactInputs (machine u)) h (compactPC b) (afterCompact b)
    (staged b u) s final SetupOk (compact_binding b) (proj1 Entry) (proj2 Entry) Exit).
Qed.
End X64ParCompactRun.
