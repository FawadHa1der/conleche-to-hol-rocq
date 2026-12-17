(** The pinned "intern_sort" entry, its actual argument list and the
    two source interpretations of the same linked numeric trace. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64AbiMemRelHidden X64InternalImage X64ReservedRun X64RomSortBytes X64RomSortCall
  AguaL AguaLCompileContext AguaLFunctionAllocation AguaLPhysicalLayout
  AguaCheckerTable AguaCheckerInlinedProgram AguaCheckerInlinedPart025.
Import ListNotations X64Words X64 X64ExecutionBound X64NumericExecution
  X64AbiMemRelHidden X64InternalImage X64ReservedRun X64RomSortBytes X64RomSortCall
  AguaLCompileContext AguaLFunctionAllocation AguaLPhysicalLayout.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomSortRun.

Lemma sort_lookup : AguaL.lookup AguaCheckerInlinedProgram "intern_sort" = Some AguaCheckerInlinedFn0831.
Proof. reflexivity. Qed.
Lemma sort_label b : checkerLabel b (functionLabel "intern_sort") = internSortPC b.
Proof.
  refine (indexed_pc "ca_f_intern_sort" 625172 b _ _).
  - vm_compute. reflexivity.
  - intro Eq. apply (f_equal U) in Eq. rewrite !U_W in Eq. discriminate.
Qed.
Lemma sort_frame : functionFrame AguaCheckerInlinedFn0831 = 7%nat.
Proof. vm_compute. reflexivity. Qed.
Lemma sort_results : statementResults (AguaL.body AguaCheckerInlinedFn0831) = 1%nat.
Proof. reflexivity. Qed.

Local Opaque checkerTable AguaCheckerInlinedProgram.
Definition sortInline d h := reservedInline "intern_sort" [regs d RAX] h.
Definition sortOriginal d h := reservedOriginal "intern_sort" [regs d RAX] h.
Definition SortExit b G h d s final :=
  ReservedExit b G "intern_sort" AguaCheckerInlinedFn0831 [regs d RAX] h s (afterSort b) final.
Definition SortOutcome b G h d s final :=
  ReservedOutcome b G "intern_sort" [regs d RAX] h s (afterSort b) final.

Theorem run_sort b G h d s :
  0 <= b -> 2633170 + b < wordModulus ->
  LayoutOk G -> layoutTable G = checkerTable -> LayoutApart (checkerImage b) G ->
  U (regs d R14) <= 4611686018427366514 -> SortEntry b G h d s ->
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\
    drive numericExecute steps s bits = Some (final,rest) /\
    SortExit b G h d s final.
Proof.
  exact (run_reserved_internal b G "intern_sort" AguaCheckerInlinedFn0831 h 3 true
    (internSortPC b) (afterSort b) d s sort_lookup (sort_label b) eq_refl
    ltac:(rewrite sort_frame; lia)).
Qed.

Theorem sort_cases b G h d s final :
  SortExit b G h d s final -> SortOutcome b G h d s final.
Proof.
  exact (reserved_cases b G "intern_sort" AguaCheckerInlinedFn0831 [regs d RAX] h s (afterSort b) final
    sort_results).
Qed.

End X64RomSortRun.
